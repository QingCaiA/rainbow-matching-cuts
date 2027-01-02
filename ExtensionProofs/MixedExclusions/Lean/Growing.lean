import AllBooks

namespace Rainbow.Diamond
open Finset Filter ChainRate Damage
variable {k n A s : ℕ}

/-- The quota is fixed before seeing the realization and both exclusions. -/
def MixedStock (k n s : ℕ) :=
  ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ U : Finset (Fin n), ∀ F : Finset (Fin k),
        U.card*n*k + F.card*(n^2+k) ≤ 3*s*n^2 →
        Rainbow.Link.Protected c (univ \ U) F Target

theorem mixed (hk : 1 ≤ k) (win : Resilient k n A)
    (fit : 3*s*n^2 ≤ A*k) : MixedStock k n s := by
  obtain ⟨w,sum,cap,ex,test⟩ := win
  refine ⟨w,sum,cap,ex,?_⟩
  intro c hc U F cost
  let Z (x y : Fin n) := x ∈ U ∨ y ∈ U
  let E := spoil c F Z
  have sym (x y) : E x y ↔ E y x := by
    unfold E spoil Z
    rw [hc.1 x y,show (x ∈ U ∨ y ∈ U) ↔ (y ∈ U ∨ x ∈ U) from or_comm]
  have drop : load univ Z ≤ 2*U.card*n := by
    unfold load Z
    rw [vertex_volume]
    linarith only [Nat.mul_le_mul_left U.card (Nat.sub_le n 1),
      Nat.mul_le_mul_right U.card (Nat.sub_le n U.card)]
  have massF : mass c univ F ≤ F.card*(2*(n^2/k+1)) :=
    mass_bound c univ F _ (fun i _ => (hc.2 i).le.trans (Nat.mul_le_mul_left 2 (cap i)))
  have pay : load univ E ≤ 2*A := by
    apply le_trans (combined_cost c univ F Z)
    apply le_trans (Nat.add_le_add drop massF)
    apply Nat.le_of_mul_le_mul_right _ hk
    linarith only [Nat.mul_le_mul_left F.card (Nat.div_mul_le_self (n^2) k),cost,fit]
  obtain ⟨f,i,_,h,g,t⟩ := recover (c := c) (F := F) (Z := Z) (test c hc E sym pay)
  refine ⟨f,i,fun x => mem_sdiff.mpr ⟨mem_univ _,?_⟩,h,g⟩
  obtain ⟨y,e⟩ := incident x
  exact fun l => t x y e (.inl l)

theorem mix_interval (s : ℕ) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ k : ℕ in atTop,
      let T := ((k:ℝ)^4 / Real.log k)^((1:ℝ)/3)
      2*k ≤ ⌊T/J⌋₊ ∧ ∀ n, 2*k ≤ n → n ≤ ⌊T/J⌋₊ → MixedStock k n s := by
  obtain ⟨J,pos,h⟩ := interval s
  refine ⟨J,pos,?_⟩
  filter_upwards [h,regular] with k z r
  dsimp only
  rw [← formula r]
  refine ⟨z.1,?_⟩
  intro n lo hi
  obtain ⟨A,fit,proof⟩ := z.2 n lo hi
  exact mixed r.pos proof fit

theorem growing (s : ℕ) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ k : ℕ in atTop,
      let T := ((k:ℝ)^4 / Real.log k)^((1:ℝ)/3)
      2*k ≤ ⌊T/J⌋₊ ∧ ∀ n, 2*k ≤ n → n ≤ ⌊T/J⌋₊ →
        Overlay.Stock Target k n (s*n/k) s := by
  obtain ⟨J,pos,h⟩ := mix_interval s
  refine ⟨J,pos,?_⟩
  filter_upwards [h] with k z
  refine ⟨z.1,?_⟩
  intro n lo hi
  obtain ⟨w,sw,_,_,f⟩ := z.2 n lo hi
  refine ⟨w,sw,?_⟩
  intro c hc U F hu hf
  apply f c hc U F
  have a := (Nat.mul_le_mul_right k hu).trans (Nat.div_mul_le_self (s*n) k)
  have b : k ≤ n^2 := le_trans (by omega : k ≤ n) (Nat.le_self_pow (by decide) n)
  linarith only [Nat.mul_le_mul_right n a,Nat.mul_le_mul_left s b,
    Nat.mul_le_mul_right (n^2+k) hf]

#print axioms mixed
#print axioms mix_interval
#print axioms growing
end Rainbow.Diamond
