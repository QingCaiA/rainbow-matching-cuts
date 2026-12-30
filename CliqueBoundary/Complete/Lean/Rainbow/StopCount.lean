import Rainbow.WeightedColumns
import Rainbow.SpineDegree
/-! A failed extension of a rainbow subdivided star freezes the same point and
colour lists across every remaining leaf and every remaining middle vertex. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Fans
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S B P W X T : Finset V} {J F : Finset C}
    {m A q L p D : ℕ} {v y : V}

def Blocked (c : V → V → C) (v : V) (W P : Finset V) (F : Finset C) (y : V) :=
  y ∉ P → ∀ j ∈ W, j ∉ P → j ≠ y → c v j ∉ F → c y j ∉ F → c v j = c y j

def mismatch (c : V → V → C) (v y j : V) := y = j ∨ c v j ≠ c y j

structure Window (c : V → V → C) (S : Finset V) (J : Finset C) (m A : ℕ) : Prop where
  sym : ∀ i j, c i j = c j i
  top : ∀ i, mass c S {i} ≤ 2*A
  tiny : ∀ i ∈ J, mass c S {i} ≤ 2*m

variable (H : Window c S J m A)
include H

lemma drop_cols (vs : v ∈ S) (ps : P.card ≤ q) (fs : F.card ≤ q) :
    (P ∪ nbr c S (F ∩ J) v).card ≤ q+q*m := by
  have b := row_palette (F := F ∩ J) (fun i hi => degree_bound H.sym vs (H.tiny i (mem_inter.mp hi).2))
  exact (card_union_le ..).trans (Nat.add_le_add ps
    (b.trans (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans fs))))

lemma agreement (vs : v ∈ S) (ps : P.card ≤ q) (fs : F.card ≤ q)
    (sub : W ⊆ nbr c S J v) (no : Blocked c v W P F y) (out : y ∉ P) :
    count W (mismatch c v y) ≤ q+q*m+1+(nbr c S F y).card := by
  have take : sel W (mismatch c v y) ⊆ insert y (P ∪ nbr c S (F ∩ J) v) ∪ nbr c S F y := by
    intro j hj
    obtain ⟨w,h⟩ := mem_sel.mp hj
    obtain ⟨s,n,l⟩ := mem_nbr.mp (sub w)
    by_cases e : j = y
    · exact mem_union_left _ (mem_insert.mpr (.inl e))
    by_cases x : j ∈ P
    · exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ x))
    by_cases a : c v j ∈ F
    · exact mem_union_left _ (mem_insert_of_mem (mem_union_right _
        (mem_nbr.mpr ⟨s,n,mem_inter.mpr ⟨a,l⟩⟩)))
    refine mem_union_right _ (mem_nbr.mpr ⟨s,Ne.symm e,?_⟩)
    exact by_contra fun b => h.elim (Ne.symm e) (fun t => t (no out _ w x e a b))
  exact (card_le_card take).trans ((card_union_le ..).trans
    (Nat.add_le_add_right ((card_insert_le ..).trans
      (Nat.add_le_add_right (drop_cols H vs ps fs) 1)) _))

lemma rectangle (vs : v ∈ S) (bs : B ⊆ S) (ps : P.card ≤ q) (fs : F.card ≤ q)
    (sub : W ⊆ nbr c S J v) (wide : 2*(q+q*m) ≤ W.card)
    (no : ∀ y ∈ B, Blocked c v W P F y) :
    B.card*W.card ≤ 2*(q+1+m)*W.card + 4*q*A := by
  let U := W \ (P ∪ nbr c S (F ∩ J) v)
  have left : W.card ≤ U.card+(q+q*m) :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (drop_cols H vs ps fs) _)
  have us : U ⊆ S := fun _ h => (mem_nbr.mp (sub (mem_sdiff.mp h).1)).1
  have line (j) (hj : j ∈ U) : B.card ≤ q+1+m+(nbr c S F j).card := by
    obtain ⟨w,g⟩ := mem_sdiff.mp hj
    obtain ⟨s,n,l⟩ := mem_nbr.mp (sub w)
    have out : j ∉ P := fun a => g (mem_union_left _ a)
    have free : c v j ∉ F := fun a => g (mem_union_right _
      (mem_nbr.mpr ⟨s,n,mem_inter.mpr ⟨a,l⟩⟩))
    have cover : B ⊆ (insert j P ∪ nbr c S {c v j} j) ∪ nbr c S F j := by
      intro y hy
      by_cases a : y ∈ insert j P
      · exact mem_union_left _ (mem_union_left _ a)
      have b : j ≠ y := fun e => a (mem_insert.mpr (.inl e.symm))
      by_cases t : c y j ∈ F
      · exact mem_union_right _ (mem_nbr.mpr ⟨bs hy,b,(H.sym y j) ▸ t⟩)
      exact mem_union_left _ (mem_union_right _ (mem_nbr.mpr ⟨bs hy,b,
        mem_singleton.mpr ((H.sym j y).trans (no y hy (fun z => a (mem_insert_of_mem z))
          j w out b free t).symm)⟩))
    exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add ((card_insert_le ..).trans
        (Nat.add_le_add_right ps 1)) (degree_bound H.sym s (H.tiny _ l)))) _))
  have fees := (total_rows (c := c) Subset.rfl us F).trans
    ((mass_bound c S F A (fun i _ => H.top i)).trans (Nat.mul_le_mul_right _ fs))
  have h := below U B.card line
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  have t : U.card ≤ W.card := card_le_card sdiff_subset
  linarith only [fees,h,Nat.mul_le_mul_right B.card (show W.card ≤ 2*U.card by omega),
    Nat.mul_le_mul_left (q+1+m) t]

lemma near_rows (vs : v ∈ S) (ts : T ⊆ S) (ps : P.card ≤ q) (fs : F.card ≤ q)
    (sub : W ⊆ nbr c S J v) (wide : 2*L*(q+q*m+1) ≤ W.card)
    (no : ∀ y ∈ T, Blocked c v W P F y) :
    ∃ Y ⊆ T, Disjoint Y P ∧
      (∀ y ∈ Y, L * count W (mismatch c v y) ≤ W.card) ∧
      T.card*W.card ≤ Y.card*W.card + q*W.card + 4*L*q*A := by
  let U := T \ P
  let Z := sel U fun y => W.card < L * count W (mismatch c v y)
  let Y := U \ Z
  have zu : Z ⊆ U := fun _ h => (mem_sel.mp h).1
  have ut : U ⊆ T := sdiff_subset
  have zc (y) (hy : y ∈ Z) : W.card ≤ 2*L*(nbr c S F y).card := by
    have h := agreement H vs ps fs sub (no y (ut (zu hy))) (mem_sdiff.mp (zu hy)).2
    linarith only [wide,Nat.mul_le_mul_left (2*L) h,(mem_sel.mp hy).2]
  have cost := below Z _ zc
  rw [← mul_sum] at cost
  have lim := (total_rows (c := c) Subset.rfl (zu.trans (ut.trans ts)) F).trans
    ((mass_bound c S F A (fun i _ => H.top i)).trans (Nat.mul_le_mul_right _ fs))
  have a : T.card ≤ U.card + P.card := card_le_card_sdiff_add_card
  have b : U.card ≤ Y.card + Z.card := card_le_card_sdiff_add_card
  refine ⟨Y,sdiff_subset.trans ut,disjoint_left.mpr (fun _ h =>
    (mem_sdiff.mp (mem_sdiff.mp h).1).2),?_,?_⟩
  · intro y hy
    exact le_of_not_gt fun e => (mem_sdiff.mp hy).2 (mem_sel.mpr ⟨(mem_sdiff.mp hy).1,e⟩)
  linarith only [cost,Nat.mul_le_mul_left (2*L) lim,
    Nat.mul_le_mul_right W.card (by omega : T.card ≤ Y.card + Z.card + q)]

end Rainbow.Fans
