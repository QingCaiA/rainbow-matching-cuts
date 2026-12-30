/-
Copyright (c) 2021 Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller
Local adaptation: proof-local sorting permutation, no exported data definitions.
-/
import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Finset.Fin

/-! Lexicographic ordering as in Mathlib.Data.Fin.Tuple.Sort. -/
namespace Rainbow.Tuple

theorem sorted_perm {n : ℕ} (f : Fin n → ℕ) :
    ∃ e : Equiv.Perm (Fin n), Monotone (f ∘ e) := by
  let g : Fin n → ℕ ×ₗ Fin n := fun i => (f i,i)
  let G := Finset.univ.image g
  have inj : Function.Injective g := fun _ _ h => (Prod.mk_inj.mp h).2
  have size : G.card = n := by
    unfold G
    rw [Finset.card_image_of_injective _ inj,Finset.card_fin]
  let H : Fin n ≃o G := Finset.orderIsoOfFin _ size
  let s (i) := (H i).val.2
  have eq (i) : (H i).val = g (s i) := by
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp (H i).property
    unfold s
    rw [← h]
  have si : Function.Injective s := by
    intro i j h
    exact H.injective (Subtype.ext ((eq i).trans ((congrArg g h).trans (eq j).symm)))
  let e := Equiv.ofBijective s (Finite.injective_iff_bijective.mp si)
  refine ⟨e,?_⟩
  intro i j h
  change f (s i) ≤ f (s j)
  have t : (H i).val ≤ (H j).val := H.monotone h
  rw [eq i,eq j] at t
  exact Prod.Lex.monotone_fst _ _ t

end Rainbow.Tuple
