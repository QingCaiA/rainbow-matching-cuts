import Rainbow.WholeMass
/-! An unconditional mass bound and its application to Wu–Yan's least
all-tail threshold. The histogram precedes the quantifier over colourings. -/
open Finset Filter
noncomputable section
namespace Rainbow.Diamond
open Routes.Port

noncomputable def coefficient := 10^60*(blockCost+1)

lemma basis_bound {m A : ℕ} (p : 1 ≤ A) (l : m ≤ rad A) :
    basis m A (cutoff A) ≤ 10^32*A := by
  have b := ceiling p
  have s := Nat.le_self_pow (show (2:ℕ) ≠ 0 by decide) (rad A)
  unfold basis cutoff
  linarith only [b,s,p,l]

lemma total_bound {n N m h A : ℕ} (nN : n ≤ N) (p : 1 ≤ A) (l : m ≤ rad A) :
    800000*A+4*(n*(labelCost*tip m+levy A h)+
      (10^12*(basis m A (cutoff A)+n*(A/h+1))+
        blockCost*(num n*basis m A (cutoff A)+10000*n*tip m))) ≤
        coefficient*chargeSize N A h m := by
  have b := basis_bound p l
  have r : num n ≤ num N := Nat.add_le_add_right (Nat.log_mono_right nN) _
  have nm : A ≤ A*num N := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have x := Nat.mul_le_mul_right (tip m) nN
  have y := Nat.mul_le_mul_right (A/h+1) nN
  have z := Nat.mul_le_mul_left blockCost (Nat.mul_le_mul r b)
  have e := Nat.mul_le_mul_left blockCost x
  unfold coefficient chargeSize labelCost levy
  linarith only [b,nm,x,y,z,e,Nat.zero_le (N*tip m),Nat.zero_le (A*num N),
    Nat.zero_le (N*(A/h+1)),Nat.zero_le (blockCost*N*tip m),
    Nat.zero_le (blockCost*A*num N),Nat.zero_le (blockCost*N*(A/h+1)),Nat.zero_le A]

theorem finite_estimate : Estimate coefficient := by
  intro N n b A k c B nN cap sz cub H heavy no
  have le : (univ : Finset (Fin n)).card ≤ N := by simpa using nN
  obtain ⟨z,hz,wide,prod⟩ := cluster H no (le.trans cap) ((Nat.mul_le_mul_left _ le).trans sz)
    ((Nat.pow_le_pow_left le 3).trans cub) heavy
  let X := nbr c univ B z
  have L : HubData c univ B b A z X := ⟨H,hz,rfl,wide,prod,le.trans cap,no⟩
  have p : 1 ≤ A := (card_pos.mpr (show (univ : Finset (Fin n)).Nonempty from
    ⟨z,mem_univ _⟩)).trans_le (le.trans cap)
  refine ⟨(clan c univ z).card,X.card,prod,(card_le_card L.sub).trans le,L.widthZ,
    class_cap H hz,?_⟩
  intro m _ lt md J small
  exact (L.combined small lt md).trans (total_bound le p md)

/-- Exact logarithmic order of the one-subdivision of K₆ minus one edge. -/
theorem exact_order : Law := transfer finite_estimate

/-- Explicit quantifiers: the same vector works for all its realizations.
A vector is supplied separately at every order in the forcing interval. -/
theorem numbered :
    (Fintype.card (W ⊕ E) = 20 ∧ Fintype.card (E × Bool) = 28) ∧
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let R := ((k:ℝ)^4 / Real.log k)^((1:ℝ)/3)
      (2*k ≤ ⌊R/L⌋₊ ∧ ∀ n, 2*k ≤ n → n ≤ ⌊R/L⌋₊ →
        ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
          (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
          ∀ c : Fin n → Fin n → Fin k, Matches w c →
            Graph.Copy c univ (Routes.Adj a b)) ∧
      ∃ N : ℕ, IsLeast {m | ∀ n ≥ m, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
        ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬Graph.Copy c univ (Routes.Adj a b)} N ∧
        R/L < N ∧ (N:ℝ) ≤ 131*R := by
  obtain ⟨L,lp,time⟩ := exact_order
  refine ⟨sizes.2.2,L,lp,?_⟩
  filter_upwards [time] with k h
  obtain ⟨stat,N,least,r⟩ := h
  refine ⟨stat,N,?_,r⟩
  have eq : {m | ∀ n ≥ m, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
        ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬Graph.Copy c univ (Routes.Adj a b)} =
      {m | Graph.Universal univ Target k m} := by
    ext m
    simp only [Set.mem_setOf_eq,Matches,Graph.Universal,Target,and_assoc]
  rw [eq]
  exact least

end Rainbow.Diamond
