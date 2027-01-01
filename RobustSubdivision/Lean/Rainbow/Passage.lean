import Rainbow.Exact
import Rainbow.Damage
import Rainbow.Combine
import Rainbow.TightShapes
import Rainbow.RateWindow

open Finset Filter
noncomputable section
namespace Rainbow.Diamond
open Routes Damage Book
open scoped Classical
variable {k n p s b d N : ℕ} {c : Fin n → Fin n → Fin k}

set_option maxHeartbeats 1500000 in
theorem incident : ∀ x, ∃ y, Target x y := by
  rintro ((x|x)|e)
  · exact ⟨.inr (.inr (x,none)),Or.inl rfl⟩
  · exact ⟨.inr (.inr (false,x)),Or.inr rfl⟩
  exact ⟨.inl (a e),Or.inl rfl⟩

lemma restore {Z : Fin n → Fin n → Prop} (sym : ∀ x y, masked c Z x y = masked c Z y x)
    (hit : Safe (masked c Z) none) :
    Rainbow.Link.Protected (masked c Z) univ {none} Target := by
  obtain ⟨f,g,inj,pass,_,clear⟩ := hit
  refine ⟨Sum.elim f g,?_,fun _ => mem_univ _,?_,?_⟩
  · rintro (x|i) (y|j) h
    · exact congrArg Sum.inl (inj h)
    · exact (pass.fresh j (mem_univ _) x h.symm).elim
    · exact (pass.fresh i (mem_univ _) y h).elim
    exact congrArg Sum.inr (pass.inj (mem_univ _) (mem_univ _) h)
  · rintro (x|i) (u|v) h (y|j) (w|z) l e <;>
      simp only [Target,Adj,Sum.elim_inl,Sum.elim_inr] at h l e <;> try contradiction
    · obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h l e
      exact .inl ⟨rfl,rfl⟩
    · rw [sym (g j)] at e
      obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h l e
      exact .inr ⟨rfl,rfl⟩
    · rw [sym (g i)] at e
      obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h l e
      exact .inr ⟨rfl,rfl⟩
    rw [sym (g i),sym (g j)] at e
    obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h l e
    exact .inl ⟨rfl,rfl⟩
  rintro (x|i) (u|v) h <;> simp only [Target,Adj,Sum.elim_inl,Sum.elim_inr] at h ⊢ <;>
    try contradiction
  · exact (clear _ (mem_univ _) ).2 x h
  rw [sym]
  exact (clear _ (mem_univ _) ).2 u h

def Resilient (k n A : ℕ) :=
  ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c →
    ∀ Z : Fin n → Fin n → Prop, (∀ x y, Z x y ↔ Z y x) → load univ Z ≤ 2*A →
      Rainbow.Link.Protected (masked c Z) univ {none} Target

noncomputable def amount (Q : ℕ) := 100*(Q+1)+mediumCost+1000000

lemma group_mass {k n : ℕ} {c : Fin n → Fin n → Fin k} {w : Fin k → ℕ}
    (h : Matches w c) {X : Finset (Fin k)} {b : ℕ} (pay : ∀ i ∈ X, w i = b) :
    mass c univ X = X.card*(2*b) := by
  rw [mass_sum]
  exact (sum_congr (s₁ := X) (s₂ := X) rfl
    (fun i hi => (h.2 i).trans (congrArg (2*·) (pay i hi)))).trans (by simp)

theorem one_table {a : ℕ}
    (hp : 1 ≤ p) (pk : p ≤ k) (hn : 2*k ≤ n) (le : n ≤ N) (bk : b ≤ p)
    (budget : 16*amount coefficient*b < p/4) (square : N^2 ≤ b^2*a)
    (sz : ChainRate.Sizes N a b d (N^2/p+1)) : Resilient k n (N^2/p+1) := by
  let A := N^2/p+1
  have hk := hp.trans pk
  have room : 12*amount coefficient*b ≤ k/2 := by
    have h : p/4 ≤ k/2 := by omega
    linarith only [budget,Nat.zero_le (amount coefficient*b),h]
  obtain ⟨w,sum,high,ex,⟨X,sx,wx⟩,shelf⟩ :=
    schedule (a := a) hk hn (bk.trans pk) (short_log sz) room
  refine ⟨w,sum,high,ex,?_⟩
  intro c hc Z sym loss
  let e := masked c Z
  have all (i) : mass c univ {i} ≤ 2*A :=
    (hc.2 i).le.trans (Nat.mul_le_mul_left 2 ((high i).trans
      (Nat.add_le_add_right ((Nat.div_le_div_right (Nat.pow_le_pow_left le 2)).trans
        (Nat.div_le_div_left pk hp)) _)))
  have use (T : Finset (Fin k)) {m : ℕ} (lo : m ≤ b) (pay : ∀ i ∈ T, w i = m) :
      mass c univ T ≤ mass e univ (T.image some)+2*A ∧
      ∀ i ∈ T.image some, mass e univ {i} ≤ 2*m := by
    have H : Caps c univ T b A :=
      ⟨hc.1,sz.ap.trans sz.ab,sz.cap',all,fun i h =>
        (hc.2 i).le.trans (Nat.mul_le_mul_left _ ((pay _ h).le.trans lo))⟩
    obtain ⟨_,_,cost⟩ := mask_control H sym (loss.trans (Nat.mul_le_mul_left _ sz.cap'))
    refine ⟨cost.trans (Nat.add_le_add_left loss _),?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    apply le_trans _ ((hc.2 j).le.trans (Nat.mul_le_mul_left _ (pay j hj).le))
    apply card_le_card
    rintro ⟨x,y⟩ h
    obtain ⟨u,v,l,g⟩ := mem_pairs.mp h
    by_cases t : Z x y
    · simp [e,masked,t] at g
    exact mem_pairs.mpr ⟨u,v,l,by simpa [e,masked,t] using g⟩
  have bp := sz.ap.trans sz.ab
  have H : Caps c univ X b A := ⟨hc.1,bp,sz.cap',all,fun i hi =>
    (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wx _ hi).le)⟩
  obtain ⟨M,_,part⟩ := mask_control H sym (loss.trans (Nat.mul_le_mul_left _ sz.cap'))
  have K : Caps e univ (X.image some) b A := by
    refine ⟨M.sym,bp,sz.cap',?_,M.small⟩
    rintro (_|i)
    · rw [mass_rows]
      apply le_trans _ loss
      refine sum_le_sum fun x _ => card_le_card fun y hy => ?_
      obtain ⟨v,j,l⟩ := mem_nbr.mp hy
      exact mem_sel.mpr ⟨v,j,by by_contra h; simp [e,masked,h] at l⟩
    apply le_trans _ (all i)
    apply card_le_card
    rintro ⟨x,y⟩ h
    obtain ⟨u,v,j,l⟩ := mem_pairs.mp h
    by_cases t : Z x y
    · simp [e,masked,t] at l
    exact mem_pairs.mpr ⟨u,v,j,by simpa [e,masked,t] using l⟩
  refine restore K.sym (Classical.byContradiction fun no => ?_)
  have cost : (mediumCost+1000000)*b^2 < mass e univ (X.image some) := by
    have t := part.trans (Nat.add_le_add_left loss _)
    rw [group_mass hc wx,sx] at t
    unfold amount at t
    unfold e
    linarith only [t,sz.cap',Nat.pow_pos bp (n := 2),Nat.zero_le (mediumCost*b^2),
      Nat.zero_le (coefficient*b^2)]
  have sq := room_cube sz square
  obtain ⟨t,h,th,hs,tb,td,low⟩ := estimate (N := N) (θ := none) (by simpa using le) sz.order
    sq.2.1 sq.1 K (by simp) cost no
  obtain ⟨j,jl,jb,jt,jd,small⟩ := choose_probe sz (by omega) th hs tb td
  obtain ⟨Y,sy,wy⟩ := shelf j jl jb
  have ap := Nat.mul_pos (by positivity : 0 < (4:ℕ)^j) sz.ap
  obtain ⟨old,bound⟩ := use Y jb wy
  have lim := low _ ap jt jd (Y.image some) (by simp) bound
  rw [group_mass hc wy,sy] at old
  have bill := probe_cost sz square th small
  have fee := Nat.mul_le_mul_left coefficient bill
  have extra : A ≤ chargeSize N A h (4^j*a) :=
    (Nat.le_mul_of_pos_right A (show 0 < num N from Nat.succ_pos _)).trans
      ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have up : 1 ≤ units b N j := by
    unfold units
    exact le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
  unfold amount at old
  linarith only [old,lim,fee,extra,bill,Nat.mul_pos up ap,Nat.zero_le (coefficient*units b N j*(4^j*a)),
    Nat.zero_le (mediumCost*units b N j*(4^j*a))]

end Rainbow.Diamond
