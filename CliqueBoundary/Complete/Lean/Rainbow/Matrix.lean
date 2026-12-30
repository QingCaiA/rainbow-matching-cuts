import Rainbow.RowBudget
import Rainbow.Counts
/-! The upper triangular parts inside X and Y and the two pieces of the
rectangle are counted separately. -/
noncomputable section
namespace Rainbow.Stairs
open Finset
variable {x y n k : ℕ}
abbrev Board (x y : ℕ) := Fin x ⊕ Fin y

noncomputable def cell (a : Fin x → Fin k) (d : Fin x → ℕ) (b : Fin y → Fin k) (i : Fin x) (j : Fin y) :=
  if j.val < d i then a i else b j

noncomputable def matrix (a : Fin x → Fin k) (d : Fin x → ℕ) (p : Fin x → Fin k) (b : Fin y → Fin k) :
    Board x y → Board x y → Fin k
  := Sum.elim (fun i => Sum.elim (fun j => p (max i j)) (cell a d b i))
       (fun j => Sum.elim (fun i => cell a d b i j) (fun t => b (max j t)))

variable (a : Fin x → Fin k) (d : Fin x → ℕ) (p : Fin x → Fin k) (b : Fin y → Fin k)

lemma symmetric (s t : Board x y) : matrix a d p b s t = matrix a d p b t s := by
  cases s <;> cases t <;> simp [matrix,max_comm]

lemma diag_count (i : Fin k) :
    (∑ u, ∑ v, if u ≠ v ∧ p (max u v) = i then 1 else 0 : ℕ) =
      2 * part p Fin.val i := by
  let g (u v : Fin x) : ℕ := if p u = i then (if v.val < u.val then 1 else 0) else 0
  have side (u v : Fin x) :
      (if u ≠ v ∧ p (max u v) = i then 1 else 0 : ℕ) = g u v + g v u := by
    rcases lt_trichotomy u v with h|rfl|h
    · simp [g,max_eq_right h.le,h.ne,h,not_lt.mpr h.le]
    · simp [g]
    simp [g,max_eq_left h.le,h.ne.symm,h,not_lt.mpr h.le]
  have one (u : Fin x) : ∑ v, g u v = if p u = i then u.val else 0 := by
    by_cases e : p u = i
    · simpa [g,e] using row_len u.val u.isLt.le
    simp [g,e]
  simp only [side,sum_add_distrib]
  rw [sum_comm (f := fun u v => g v u)]
  simp only [one,part,two_mul]

lemma rect_count (bd : ∀ i, d i ≤ y) (i : Fin k) :
    (∑ u, ∑ v, if cell a d b u v = i then 1 else 0 : ℕ) + part b Fin.val i =
      part a d i + part b (fee d) i := by
  let g (u : Fin x) (v : Fin y) : ℕ := if a u = i then (if v.val < d u then 1 else 0) else 0
  let h (u : Fin x) (v : Fin y) : ℕ := if b v = i then (if v.val < d u then 0 else 1) else 0
  have side (u v) : (if cell a d b u v = i then 1 else 0 : ℕ) = g u v + h u v := by
    by_cases e : v.val < d u <;> simp [cell,g,h,e]
  have one (u) : ∑ v, g u v = if a u = i then d u else 0 := by
    by_cases e : a u = i
    · simpa [g,e] using row_len _ (bd u)
    simp [g,e]
  have two (v) : (∑ u, h u v) + (if b v = i then v.val else 0) =
      if b v = i then fee d v else 0 := by
    by_cases e : b v = i <;> simp [h,fee,e,add_comm]
  simp only [side,sum_add_distrib,one,part]
  rw [sum_comm (f := h),add_assoc,← sum_add_distrib, sum_congr rfl (fun j _ => two j)]

lemma double {V : Type} [Fintype V] [DecidableEq V] (c : V → V → Fin k) (i : Fin k) :
    mass c univ {i} = ∑ u, ∑ v, if u ≠ v ∧ c u v = i then 1 else 0 := by
  simp only [mass,pairs,card_filter,sum_product,mem_singleton]

set_option maxHeartbeats 800000 in
lemma matrix_mass (bd : ∀ i, d i ≤ y) (i : Fin k) :
    mass (matrix a d p b) univ {i} =
      2*(part p Fin.val i + part a d i + part b (fee d) i) := by
  rw [double]
  simp only [Board,Fintype.sum_sum_type, matrix,Sum.elim_inl,Sum.elim_inr,ne_eq,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,not_false_eq_true,true_and,sum_add_distrib]
  rw [sum_comm (f := fun (v : Fin y) (u : Fin x) =>
    if cell a d b u v = i then (1:ℕ) else 0)]
  have t := rect_count a d b bd i
  have h := diag_count p i
  have l := diag_count b i
  simp only [ne_eq] at h l
  rw [h,l]
  omega

lemma transfer_mass {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (c : V → V → Fin k) (e : U ≃ V) (i : Fin k) :
    mass (fun u v => c (e u) (e v)) univ {i} = mass c univ {i} := by
  rw [double,double,← Equiv.sum_comp e (fun x => ∑ v, if x ≠ v ∧ c x v = i then 1 else 0)]
  apply sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp e (fun v => if e u ≠ v ∧ c (e u) v = i then 1 else 0)]
  simp [e.injective.eq_iff]

end Rainbow.Stairs
