import Rainbow.WholeMass
import Rainbow.LogBudget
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
    900000*A+64*n*(A/h+1)+4*(n*(labelCost*tip m+levy A h)+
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

theorem estimate {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {N b A : ℕ} {c : V → V → C} {θ : C} {S : Finset V} {B : Finset C}
    (nN : S.card ≤ N) (cap : N ≤ A) (sz : A*N ≤ b^3) (cub : N^3 ≤ b^4)
    (H : Caps c S B b A) (live : θ ∉ B)
    (heavy : (mediumCost+1000000)*b^2 < mass c S B) (no : ¬Safe c θ) :
    ∃ t h : ℕ, 5*b^2 < t*h ∧ h ≤ N ∧ t ≤ b+1 ∧ t ≤ 2*(Nat.sqrt A+1) ∧
      ∀ m : ℕ, 1 ≤ m → m+1 < t → m ≤ Nat.sqrt A+1 → ∀ J : Finset C,
        θ ∉ J → (∀ i ∈ J, mass c S {i} ≤ 2*m) →
        mass c S J ≤ coefficient*chargeSize N A h m := by
  obtain ⟨z,X,L⟩ := platform H live no (nN.trans cap) ((Nat.mul_le_mul_left _ nN).trans sz)
    ((Nat.pow_le_pow_left nN 3).trans cub) heavy
  have p : 1 ≤ A := (card_pos.mpr ⟨z,L.root⟩).trans_le (nN.trans cap)
  refine ⟨_,X.card,L.amount,(card_le_card L.sub).trans nN,L.enough,L.room.trans (by omega),?_⟩
  intro m _ lt md J l small
  exact (L.combined l small lt md).trans (total_bound nN p md)

end Rainbow.Diamond
