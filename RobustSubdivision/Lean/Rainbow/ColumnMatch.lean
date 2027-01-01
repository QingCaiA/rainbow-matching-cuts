import Rainbow.LeafCycle
import Rainbow.RecordPool

/-! From row-wise dispersion to agreement with one baseline column vector.
No independence between the two coordinates is assumed. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes Book Routes.Port
open scoped Classical

variable {V C R : Type*} [DecidableEq R] [DecidableEq C] [Fintype C]
   {c : V → V → C} {T U : Finset R} {z : V} {p m : R → V} {l : R → C}
   {B : Finset C} {bad : R → R → Prop} {s d : ℕ}

lemma unions {P Q : R → Prop} {a b : ℕ} (h : count T P ≤ a) (g : count T Q ≤ b) :
    count T (fun r => P r ∨ Q r) ≤ a+b :=
  (card_le_card (show sel T (fun i => P i ∨ Q i) ⊆ sel T P ∪ sel T Q from
    fun _ ht => mem_union.mpr ((mem_sel.mp ht).2.imp
      (fun e => mem_sel.mpr ⟨(mem_sel.mp ht).1,e⟩)
      (fun e => mem_sel.mpr ⟨(mem_sel.mp ht).1,e⟩)))).trans
    ((card_union_le ..).trans (Nat.add_le_add h g))

lemma cutoff_rows {D : R → R → Prop} {k v : ℕ}
    (wide : ∀ r ∈ T, count T (D r) ≤ k) (pay : 10*k ≤ v) (vp : 1 ≤ v) :
    10 * count T (fun r => v < count T (fun t => D t r)) ≤ T.card := by
  let F := sel T (fun r => v < count T (fun t => D t r))
  have low := below F v (fun _ h => (mem_sel.mp h).2.le)
  have sub : F ⊆ T := fun _ h => (mem_sel.mp h).1
  have high := low.trans (sum_le_sum_of_subset sub)
  rw [← swap_count T T D] at high
  apply Nat.le_of_mul_le_mul_right _ vp
  change 10 * F.card * v ≤ _
  linarith only [high.trans (times _ k wide),Nat.mul_le_mul_left T.card pay]

lemma align {S : Finset V}
    (px : ∀ r ∈ T, p r ∈ S) (my : ∀ r ∈ T, m r ∈ S)
    (enough : 10^8*d ≤ T.card) (dp : 1 ≤ d)
    (long : ∀ r ∈ T, count T (fun t => Rich c 50 (p r) (p t)) ≤ d)
    (mult : ∀ v, count T (fun t => m t = v) ≤ d)
    (spread : ∀ r ∈ T, ∀ i, count T (fun t => c (p r) (m t) = i) ≤ d)
    (few : ∀ r ∈ T, count T (fun t => c (p r) (m t) ∈ B) ≤ d) :
    ∃ l : R → C, (∃ v, ∀ r, l r = c v (m r)) ∧ ∃ U ⊆ T, 2*T.card ≤ 3*U.card ∧
      (∀ i, count T (fun r => l r = i) ≤ d) ∧ (∀ r ∈ U, l r ∉ B) ∧
      (∀ r ∈ U, count T (fun t => c (p r) (m t) ≠ l t) ≤ 1200*d) ∧
      (∀ r ∈ U, count U (fun t => c (p t) (m r) ≠ l r) ≤ 1200*d) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨P⟩ := off_rich c S 50
  let L (t) := c (p a) (m t)
  let E (r t) := c (p r) (m t) ≠ L t ∧ ¬Rich c 50 (p a) (p r)
  have cost (r) (hr : r ∈ T) : count T (E r) ≤ 102*d := by
    let F := P.L (p a) (p r)
    have lim (x) (hx : x ∈ T) : count T (fun t => c (p x) (m t) ∈ F) ≤ 50*d :=
      (by_label _ F _ (fun t => c (p x) (m t)) d (fun _ _ h => h)
        (fun i _ => (smaller (fun _ _ e => e.2)).trans (spread x hx i))).trans
        (Nat.mul_le_mul_right _ (P.size _ (px _ ha) _ (px _ hr)))
    apply le_trans _ (show d+(d+(50*d+50*d)) ≤ 102*d by omega)
    apply le_trans _ (unions (mult (p a)) (unions (mult (p r))
      (unions (lim a ha) (lim r hr))))
    apply smaller
    intro t ht e
    by_cases u : m t = p a
    · exact .inl u
    by_cases v : m t = p r
    · exact .inr (.inl v)
    exact .inr (.inr ((P.hit _ (px _ ha) _ (px _ hr) e.2 _ (my _ ht) (Ne.symm u)
      (Ne.symm v)).resolve_left (Ne.symm e.1)))
  let J := sel T fun r => Rich c 50 (p a) (p r) ∨ L r ∈ B ∨
    1200*d < count T (fun t => E t r)
  have total : 10*J.card ≤ T.card + 20*d := by
    have row := cutoff_rows cost (show 10*(102*d) ≤ 1200*d by omega) (by omega)
    have u := unions (long _ ha) (unions (few _ ha)
      (le_refl (count T (fun r => 1200*d < count T (fun t => E t r)))))
    unfold J L
    unfold count at *
    omega
  let U := T \ J
  have safe (r) (hr : r ∈ U) : ¬ Rich c 50 (p a) (p r) ∧ L r ∉ B ∧
      count T (fun t => E t r) ≤ 1200*d := by
    have h := fun q => (mem_sdiff.mp hr).2 (mem_sel.mpr ⟨(mem_sdiff.mp hr).1,q⟩)
    exact ⟨fun v => h (.inl v),fun v => h (.inr (.inl v)),
      le_of_not_gt fun v => h (.inr (.inr v))⟩
  have short : T.card ≤ U.card + J.card := card_le_card_sdiff_add_card
  refine ⟨L,⟨p a,fun _ => rfl⟩,U,sdiff_subset,by omega,spread _ ha,fun _ h => (safe _ h).2.1,?_,?_⟩
  · intro r hr
    apply le_trans _ (show 102*d ≤ 1200*d by omega)
    exact (smaller (fun _ _ h => ⟨h,(safe r hr).1⟩)).trans (cost r (sdiff_subset hr))
  intro r hr
  have l := (safe _ hr).2.2
  exact (csub (show U ⊆ T from sdiff_subset) (fun t ht h => ⟨h,(safe _ ht).1⟩)).trans l

end Rainbow.Diamond
