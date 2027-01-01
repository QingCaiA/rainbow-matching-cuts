import Rainbow.Laws
open Finset Filter
noncomputable section
namespace Rainbow.Diamond
open ChainRate

/-- We can keep any prescribed first copy. Even its full matrix palette fits. -/
theorem extend_first {k n : ℕ} {c : Fin n → Fin n → Fin k}
    (h : Overlay.Fresh c Target 20 400) {f : W ⊕ E → Fin n}
    (i : Function.Injective f) (u : Rainbow.Link.Unique c Target f) :
    Rainbow.Link.Protected c (univ \ univ.image f)
      (univ.image fun e : (W ⊕ E) × (W ⊕ E) => c (f e.1) (f e.2)) Target ∧
    Graph.Copy c univ (Overlay.union Target Target) := by
  have z := h (univ.image f)
    (univ.image fun e : (W ⊕ E) × (W ⊕ E) => c (f e.1) (f e.2))
    (card_image_le.trans (by simp [sizes.2.2.1]))
    (card_image_le.trans (by simp [sizes.2.2.1]))
  exact ⟨z,Overlay.splice i (fun x => mem_image_of_mem f (mem_univ x)) u z
    (fun x y _ => mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)⟩

def DoubleAt (k n : ℕ) :=
  ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c →
      Overlay.Fresh c Target 20 400 ∧ Graph.Copy c univ (Overlay.union Target Target)

/-- Includes the least all-tail statement, not just failure at a single order. -/
theorem double_order :
    (Fintype.card (W ⊕ E) = 20 ∧ Fintype.card (E × Bool) = 28) ∧
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let R := ((k:ℝ)^4 / Real.log k)^((1:ℝ)/3)
      (2*k ≤ ⌊R/L⌋₊ ∧ ∀ n, 2*k ≤ n → n ≤ ⌊R/L⌋₊ → DoubleAt k n) ∧
      ∃ N : ℕ, IsLeast {m | ∀ n ≥ m, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
        ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
          ¬Graph.Copy c univ (Overlay.union Target Target)} N ∧
        R/L < N ∧ (N:ℝ) ≤ 131*R := by
  obtain ⟨L,lp,time⟩ := robust_interval 400
  refine ⟨sizes.2.2,L,lp,?_⟩
  filter_upwards [time,regular,upper] with k h reg top
  dsimp only
  rw [← formula reg]
  have both (n) (lo : 2*k ≤ n) (hi : n ≤ ⌊rate k/L⌋₊) : DoubleAt k n := by
    obtain ⟨w,sum,hit⟩ := h.2 n lo hi
    refine ⟨w,sum,any_budget reg.pos w sum,?_⟩
    intro c hc
    have fresh : Overlay.Fresh c Target 20 400 :=
      fun U F u f => hit c hc U F (by omega) f
    obtain ⟨f,i,_,d,_⟩ := fresh ∅ ∅ (by simp) (by simp)
    exact ⟨fresh,(extend_first fresh i d).2⟩
  obtain ⟨w,sum,ex,all⟩ := both _ h.1 le_rfl
  obtain ⟨M,least,cap⟩ := top
  have bad : Overlay.Failure (Overlay.union Target Target) k ⌊rate k/L⌋₊ :=
    ⟨w,sum,ex,fun c hc => (all c hc).2⟩
  obtain ⟨N,u,low,hi⟩ := Overlay.finish bad (Overlay.left_tail _ least.1)
  refine ⟨⟨h.1,both⟩,N,?_,Nat.lt_of_floor_lt low,(Nat.cast_le.mpr hi).trans cap⟩
  simpa only [Matches,Graph.Universal,and_assoc] using u

end Rainbow.Diamond

namespace Rainbow.SubBooks
open ChainRate Damage Dual Diamond

theorem three_pages :
    ∃ J K : ℕ, 0 < J ∧ (2*J)^2 ≤ K ∧ ∀ k ≥ K, ∀ r : ℕ, 1 ≤ r → r*(2*J)^2 ≤ k →
      let T := min (((k:ℝ)^4 / Real.log k)^((1:ℝ)/3)) (Real.sqrt ((k:ℝ)^3/r))
      let n := ⌊T/J⌋₊
      2*k ≤ n ∧ Together Target (many (Book.adj 3) r) k n ∧
      ∃ N : ℕ, IsLeast {i | Graph.Universal univ
          (Overlay.union Target (many (Book.adj 3) r)) k i} N ∧
        n < N ∧ T / J < N ∧ (N:ℝ) ≤ 131*T := by
  obtain ⟨J,jp,w⟩ := generic_lower 3 (G := Target) (robust_interval 0)
  obtain ⟨K,base⟩ := eventually_atTop.1
    (regular.and (w.and (generic_upper (G := Target) (t := 3) Diamond.upper (by decide))))
  refine ⟨J,max K ((2*J)^2),jp,le_max_right ..,?_⟩
  intro k hk r rp few
  obtain ⟨reg,l,u⟩ := base k ((le_max_left ..).trans hk)
  dsimp only
  rw [← formula reg]
  obtain ⟨wide,hit⟩ := l r rp few
  obtain ⟨M,tail,cap⟩ := u r rp ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (2*J)^2)).trans few)
  obtain ⟨N,least,fail,ub⟩ := Overlay.finish hit.bad tail
  exact ⟨wide,hit,N,least,fail,Nat.lt_of_floor_lt fail,(Nat.cast_le.mpr ub).trans cap⟩

end Rainbow.SubBooks
