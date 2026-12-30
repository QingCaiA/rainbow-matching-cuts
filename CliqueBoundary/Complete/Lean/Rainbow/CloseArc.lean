import Rainbow.Spokes
import Rainbow.ArmLayout
/-! A forest and one extra edge among the three remaining core vertices. -/
noncomputable section
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Fans
open Book Routes
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {X : Finset V} {F : Finset C}
    {r h m : ℕ} {z : V}

noncomputable def arc (r : ℕ) : E r := .inl ⟨(1,3),by decide⟩
noncomputable def leftEdge (r : ℕ) : E r := .inl ⟨(1,2),by decide⟩
noncomputable def rightEdge (r : ℕ) : E r := .inl ⟨(2,3),by decide⟩
noncomputable def tri (r : ℕ) := internal (a r) (b r) (hub r)ᶜ

lemma tri_mem {e : E r} (he : e ∈ (tri r).erase (arc r)) :
    e = leftEdge r ∨ e = rightEdge r := by
  obtain ⟨n,l⟩ := mem_erase.mp he
  obtain ⟨u,w⟩ := mem_internal.mp l
  cases e with
  | inr j => simp [hub,b] at w
  | inl i =>
    simp [hub,a] at u
    have test : ∀ i : Pair, i.val.1 ≠ 0 → i.val ≠ (1,3) →
        i.val = (1,2) ∨ i.val = (2,3) := by decide
    have t := test i u (fun e => n (congrArg Sum.inl (Subtype.ext e)))
    exact t.imp (fun e => congrArg Sum.inl (Subtype.ext e))
      (fun e => congrArg Sum.inl (Subtype.ext e))

lemma tri_wood (r : ℕ) : Wood (a r) (b r) ((tri r).erase (arc r)) := by
  intro U un D cut inc
  rcases D.eq_empty_or_nonempty with e|⟨i,hi⟩
  · rw [e,card_empty];exact card_pos.mpr un
  have yes (j) (hj : j ∈ D) : a r j ∈ U := (inc j hj).1
  have mono : Set.InjOn (a r) ↑D := by
    intro u hu v hv eq
    have d : a r (leftEdge r) ≠ a r (rightEdge r) :=
      fun e => (by decide : (1:K) ≠ 2) (Sum.inl.inj e)
    rcases tri_mem (cut hu) with rfl|rfl <;> rcases tri_mem (cut hv) with rfl|rfl
    · rfl
    · exact (d eq).elim
    · exact (d eq.symm).elim
    rfl
  obtain ⟨j,hj,last⟩ := exists_max_image D (fun e =>
    Sum.elim (fun x : K => x.val) (fun _ => 0) (b r e)) ⟨i,hi⟩
  have fresh : b r j ∉ D.image (a r) := by
    intro l
    obtain ⟨u,hu,eq⟩ := mem_image.mp l
    have x := last u hu
    rcases tri_mem (cut hu) with rfl|rfl <;> rcases tri_mem (cut hj) with rfl|rfl <;>
      simp [a,b,leftEdge,rightEdge] at eq x
    exact (by decide : ¬((3:K).val ≤ (2:K).val)) x
  rw [← card_image_of_injOn mono]
  exact card_lt_card ⟨image_subset_iff.mpr yes,fun h => fresh (h (inc j hj).2)⟩

set_option maxHeartbeats 1000000 in
lemma close_one {W E : Type*} [Fintype W] [Fintype E] [DecidableEq E] {a b : E → W}
    {J : Finset E} {e : E} (sym : ∀ x y, c x y = c y x)
    (cap : ∀ i, mass c X {i} ≤ 2*(m*m))
    (slope : ∀ x ∈ X, mass c (insert z X) {c z x} ≤ 2*m) (out : z ∉ X)
    (wood : Wood a b (J.erase e)) (ne : ∀ i, a i ≠ b i)
    (size : Fintype.card W + 3*Fintype.card E + F.card + 3 ≤ h)
    (big : spokeCost h * m ≤ X.card) (pos : 1 ≤ m) :
    ∃ (f : W → V) (g : E → V), (∀ x, f x ∈ X) ∧ Function.Injective f ∧
      Routes.Placed c a b f g J ∧ (∀ i ∈ J, g i ∈ insert z X) ∧
      ∀ i ∈ J, ∀ x, End a b i x → c (f x) (g i) ∉ F := by
  obtain ⟨f,g,inside,inj,p,mid,clear,avoid,paint,sep⟩ :=
    spoke_grove sym cap slope out wood ne size big pos
  let g' (i : E) := if i=e then z else g i
  have no (i) (hi : i ∈ J.erase e) : g i ≠ z := fun u => out (u ▸ mid i hi)
  refine ⟨f,g',inside,inj,?_,?_,?_⟩
  · constructor
    · intro i hi x
      by_cases u : i=e
      · simpa only [g',if_pos u] using (show z ≠ f x from fun e => out (e.symm ▸ inside x))
      simpa only [g',if_neg u] using p.fresh i (mem_erase.mpr ⟨u,hi⟩) x
    · intro i hi j hj l
      unfold g' at l
      split_ifs at l with u v w
      · exact u.trans v.symm
      · exact (no j (mem_erase.mpr ⟨v,hj⟩) l.symm).elim
      · exact (no i (mem_erase.mpr ⟨u,hi⟩) l).elim
      exact p.inj (mem_erase.mpr ⟨u,hi⟩) (mem_erase.mpr ⟨w,hj⟩) l
    intro i hi j hj x y hx hy l
    unfold g' at l
    split_ifs at l with u v w
    · rw [sym _ z,sym (f y) z] at l
      exact ⟨u.trans v.symm,paint l⟩
    · rw [sym (f x) z] at l
      exact (sep j (mem_erase.mpr ⟨v,hj⟩) y hy x l.symm).elim
    · rw [sym (f y) z] at l
      exact (sep i (mem_erase.mpr ⟨u,hi⟩) x hx y l).elim
    exact p.unique i (mem_erase.mpr ⟨u,hi⟩) j (mem_erase.mpr ⟨w,hj⟩) x y hx hy l
  · intro i hi
    unfold g'
    split
    · exact mem_insert_self ..
    next h => exact mem_insert_of_mem (mid i (mem_erase.mpr ⟨h,hi⟩))
  intro i hi x hx
  unfold g'
  split
  · rw [sym];exact clear x
  next h => exact avoid i (mem_erase.mpr ⟨h,hi⟩) x hx

end Rainbow.Fans
