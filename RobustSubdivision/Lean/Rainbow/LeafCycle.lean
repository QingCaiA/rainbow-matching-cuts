import Rainbow.Six
import Rainbow.Shielded

/-! Column agreement can be used from either end. On a directed triangle of
leaves each diagonal colour and each column colour is used exactly once. -/
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes Book
variable {V C R : Type*} [DecidableEq R] [DecidableEq C] [Fintype C]
   {c : V → V → C} {θ : C} {T : Finset R} {z : Bool → V} {p m : R → V} {l : R → C}
   {B : Finset C} {bad : R → R → Prop} {s d : ℕ}

noncomputable def leaf (i : I) : Stem := .inl (some i)
noncomputable def arc (i : I) (t : Bool) : Stem := .inl (pole i t)

theorem leaf_cycle (liveB : θ ∉ B) (zi : Function.Injective z) (sym : ∀ x y, c x y = c y x) (rev : ∀ x y, bad x y → bad y x)
    (bound : ∀ x ∈ T, count T (bad x) ≤ d)
    (cap : ∀ i, mass (fun r t => c (p r) (p t)) T {i} ≤ 2*(s*s))
    (fib : ∀ i, count T (fun y => l y = i) ≤ s)
    (diag : ∀ y ∈ T, (nbr (fun r t => c (p r) (p t)) T {l y} y).card ≤ s)
    (err : 10*d ≤ s) (big : Shielded.cost 10 * s ≤ T.card) (pos : 1 ≤ s)
    (live : ∀ r ∈ T, Ready c z (p r) ∧ Away z (m r) ∧ m r ≠ p r ∧
      c (p r) (m r) ∈ B ∧ l r ∉ B)
    (dis : ∀ r ∈ T, ∀ t ∈ T, r ≠ t → ¬ bad r t →
      p r ≠ p t ∧ m r ≠ m t ∧ m r ≠ p t ∧
      c (p r) (m r) ≠ c (p t) (m t) ∧ c (p r) (p t) ∉ B)
    (direct : ∃ e : Bool, ∀ r ∈ T, ∀ t ∈ T, r ≠ t → ¬ bad r t →
      c (p t) (m r) = l (if e then r else t)) :
    Safe c θ := by
  obtain ⟨f,loc,inj,mono,apart,clean,free,avoid,uniq⟩ := Shielded.labelled_forest
    (F := {θ}) tree_symm tree_irrefl tree_thin rev bound (fun r t => sym (p r) (p t))
    cap fib diag err (by simp [Stem,Four,I,Fintype.card_sum]) big pos
  obtain ⟨e,dir⟩ := direct
  have sep (x y : Stem) (ne : x ≠ y) := dis (f x) (loc x) (f y) (loc y)
    (fun h => ne (inj h)) (apart x y ne)
  have own (i : I) := live (f (leaf i)) (loc _)
  have side (i : I) : leaf i ≠ leaf (cyc i) :=
    fun h => different i (Option.some.inj (Sum.inl.inj h)).symm
  let slot := fun i : I => if e then leaf i else leaf (cyc i)
  have col (i : I) : c (p (f (leaf (cyc i)))) (m (f (leaf i))) = l (f (slot i)) := by
    rw [dir _ (loc _) _ (loc _) (fun h => side i (inj h)) (apart _ _ (side i))]
    cases e <;> rfl
  have other (i : I) : c (p (f (leaf (cyc i)))) (m (f (leaf i))) ∉ B :=
    (col i).symm ▸ (live _ (loc (slot i))).2.2.2.2
  have ok (i : I) (t : Bool) : tree (arc i t) (.inr i) := ⟨i,t,.inl ⟨rfl,rfl⟩⟩
  have no (i : I) (t : Bool) : c (p (f (arc i t))) (p (f (.inr i))) ∉ B :=
    (sep _ _ (show arc i t ≠ .inr i from Sum.inl_ne_inr)).2.2.2.2
  refine from_frame (z := z) (f := fun v => p (f v)) (g := fun i => m (f (leaf i))) sym zi
    ⟨?_,fun v => ready_away (live _ (loc v)).1,fun v => (live _ (loc _)).1,?_,?_,?_,?_,?_⟩ ?_ ?_
  · intro i j a
    exact by_contra fun h => (sep i j h).1 a
  · intro i j a
    exact Option.some.inj (Sum.inl.inj (show leaf i = leaf j from
      by_contra fun h => (sep _ _ h).2.1 a))
  · refine fun i => ⟨(own i).2.1,?_⟩
    intro v
    by_cases h : leaf i = v
    · subst v; exact (own i).2.2.1
    exact (sep _ _ h).2.2.1
  · intro i j t u a
    rcases uniq _ _ (ok i t) _ _ (ok j u) a with ⟨l',r⟩|⟨h,_⟩
    · obtain rfl := Sum.inr.inj r
      exact ⟨rfl,by cases t <;> cases u <;> simp [arc,pole] at l' ⊢⟩
    cases h
  · rintro i j v w (h|h) (k|k) a <;> subst v w
    · have h : leaf i = leaf j := by_contra fun h => (sep _ _ h).2.2.2.1 a
      exact ⟨Option.some.inj (Sum.inl.inj h),Option.some.inj (Sum.inl.inj h)⟩
    · exact (other j (a ▸ (own i).2.2.2.1)).elim
    · exact (other i (a.symm ▸ (own j).2.2.2.1)).elim
    have h := mono ((col i).symm.trans (a.trans (col j)))
    have eq : i = j := by
      cases e
      · exact cycle_inj (Option.some.inj (Sum.inl.inj h))
      exact Option.some.inj (Sum.inl.inj h)
    exact ⟨eq,congrArg cyc eq⟩
  · rintro i j t v (h|h) a <;> subst v
    · exact no i t (a.symm ▸ (own j).2.2.2.1)
    exact avoid _ _ (ok i t) _ (a.trans (col j))
  · exact fun i t e => free _ _ (ok i t) (mem_singleton.mpr e)
  rintro i v (h|h) <;> subst v
  · exact fun e => liveB (e ▸ (own i).2.2.2.1)
  exact fun e => clean _ (mem_singleton.mpr ((col i).symm.trans e))

end Rainbow.Diamond
