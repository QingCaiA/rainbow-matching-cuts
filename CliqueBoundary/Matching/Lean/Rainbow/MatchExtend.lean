import Rainbow.Reroute
import Rainbow.Join

/-! Reserve colours at the ends, then re-route every edge of a matching.
The protected colours of the current edge may be used, but those of
any other outstanding edge remain available. Adapted from Rainbow.Extend. -/
noncomputable section
namespace Rainbow.Routes
open Finset
open scoped Classical
variable {W E V C : Type*} {c : V → V → C} {a b : E → W} {d : ℕ}
variable [Fintype W] [Fintype E]

theorem extend_matching {f : W → V} {g₀ : E → V} {D J : Finset E}
    {P : E → Finset V} {L : E → Finset C} {S : Finset V} {z : V}
    (sub : D ⊆ J) (pre : Placed c a b f g₀ D)
    (oldS : ∀ i ∈ D, g₀ i ∈ S)
    (free : Clear c a b f g₀ P L D)
    (protect : ∀ i ∈ D, ∀ x, End a b i x → ∀ y, c (f x) (g₀ i) ≠ c (f y) z)
    (labels : Function.Injective (fun x => c (f x) z))
    (unused : ∀ i ∈ J \ D, ∀ x, End a b i x → c (f x) z ∉ L i)
    (matchE : ∀ i ∈ J \ D, ∀ j ∈ J \ D, ∀ x, End a b i x → End a b j x → i = j)
    (ready : ∀ i ∈ J \ D, Replaceable c S d (f (a i)) (f (b i)) z)
    (room : ∀ i ∈ J \ D, Fintype.card W + 2*Fintype.card E + (P i).card + (L i).card ≤ d) :
    ∃ g, Placed c a b f g J ∧ (∀ i ∈ J, g i ∈ S) ∧ Clear c a b f g P L J ∧
      ∀ i ∈ D, g i = g₀ i := by
  classical
  let labelsOut (i : E) := (univ.filter fun x => ¬ End a b i x).image (fun x => c (f x) z)
  let ban (i : E) := L i ∪ labelsOut i
  suffices step : ∀ U ⊆ J, D ⊆ U →
      ∃ g, Placed c a b f g U ∧ (∀ j ∈ U, g j ∈ S ∧ g j ∉ P j ∧
      ∀ x, End a b j x → c (f x) (g j) ∉ ban j) ∧ ∀ j ∈ D, g j = g₀ j by
    obtain ⟨g,ok,good,same⟩ := step J Subset.rfl sub
    exact ⟨g,ok,fun i hi => (good i hi).1,fun i hi => ⟨(good i hi).2.1,fun x e m =>
      (good i hi).2.2 x e (mem_union_left _ m)⟩,same⟩
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro uj du
    by_cases u : U ⊆ D
    · have : U = D := Subset.antisymm u du
      subst U
      refine ⟨g₀,pre,fun j hj => ⟨oldS j hj,(free j hj).1,fun x hx m => ?_⟩,fun _ _ => rfl⟩
      rcases mem_union.mp m with e|e
      · exact (free j hj).2 x hx e
      obtain ⟨y,_,eq⟩ := mem_image.mp e
      exact protect j hj x hx y eq.symm
    obtain ⟨i,hiU,hiD⟩ := not_subset.mp u
    have ij : i ∈ J \ D := mem_sdiff.mpr ⟨uj hiU,hiD⟩
    let I := U.erase i
    have hi : i ∉ I := by simp [I]
    have tail : D ⊆ I := fun j hj => mem_erase.mpr
      ⟨fun e => hiD (e ▸ hj),du hj⟩
    obtain ⟨g,hg,clear,agree⟩ := ih I (erase_ssubset hiU) ((erase_subset ..).trans uj) tail
    rw [show U = insert i I from (insert_erase hiU).symm]
    let T := univ.image f ∪ I.image g
    let Q := inks c a b f g I
    let F := Q ∪ ban i
    have space := room i ij
    have small : (T ∪ P i).card ≤ d := by
      have n : T.card ≤ Fintype.card W + Fintype.card E :=
        (card_union_le _ _).trans (Nat.add_le_add
          (card_image_le.trans (card_le_univ _)) (card_image_le.trans (card_le_univ _)))
      exact (card_union_le _ _).trans (by omega)
    have few : F.card ≤ d := by
      have z' : Q.card ≤ 2*Fintype.card E := inks_size ..
      have y : (labelsOut i).card ≤ Fintype.card W := card_image_le.trans (card_le_univ _)
      have u' : (ban i).card ≤ (L i).card + (labelsOut i).card := card_union_le ..
      exact (card_union_le _ _).trans (by omega)
    have hold (x) (e : End a b i x) : c (f x) z ∉ F := by
      have skip (j) (hj : j ∈ I) (y) (hy : End a b j y) : c (f y) (g j) ≠ c (f x) z := by
        by_cases v : j ∈ D
        · rw [agree j v]; exact protect j v y hy x
        have jj : j ∈ J \ D := mem_sdiff.mpr ⟨uj (mem_erase.mp hj).2,v⟩
        have miss : ¬ End a b j x := fun h => (mem_erase.mp hj).1 (matchE j jj i ij x h e)
        intro eq
        apply (clear j hj).2.2 _ hy
        rw [eq]
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,miss⟩))
      intro r
      rcases mem_union.mp r with r|r
      · rcases mem_union.mp r with l|l <;> obtain ⟨j,hj,eq⟩ := mem_image.mp l
        · exact skip j hj _ (.inl rfl) eq
        exact skip j hj _ (.inr rfl) eq
      rcases mem_union.mp r with l|l
      · exact unused i ij x e l
      obtain ⟨y,hy,eq⟩ := mem_image.mp l
      exact (mem_filter.mp hy).2 ((labels eq).symm ▸ e)
    obtain ⟨v,sv,nv,_,_,diff,l,r⟩ := ready i ij _ F small few (hold _ (.inl rfl)) (hold _ (.inr rfl))
    have new : v ∉ T := fun k => nv (mem_union_left _ k)
    have notP : v ∉ P i := fun k => nv (mem_union_right _ k)
    have avoid (x : W) (hx : End a b i x) : c (f x) v ∉ F := by
      rcases hx with rfl|rfl
      · exact l
      exact r
    have old (j : E) (hj : j ∈ I) (x : W) (hx : End a b j x) : c (f x) (g j) ∈ F := by
      apply mem_union_left
      rcases hx with rfl|rfl
      · exact mem_union_left _ (mem_image_of_mem (fun j => c (f (a j)) (g j)) hj)
      exact mem_union_right _ (mem_image_of_mem (fun j => c (f (b j)) (g j)) hj)
    let h := Function.update g i v
    have at_i : h i = v := Function.update_self ..
    have eq (j : E) (hj : j ∈ I) : h j = g j :=
      Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    have out (j : E) (hj : j ∈ I) : v ≠ g j :=
      fun e => new (mem_union_right _ (mem_image.mpr ⟨j,hj,e.symm⟩))
    have pass : ∀ j ∈ insert i I, h j ∈ S ∧ h j ∉ P j ∧
        ∀ x, End a b j x → c (f x) (h j) ∉ ban j := by
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [at_i]
        exact ⟨sv,notP,fun x hx z => avoid x hx (mem_union_right _ z)⟩
      rw [eq j hj]
      exact clear j hj
    refine ⟨h,⟨?_,?_,?_⟩,pass,fun j hj => (eq j (tail hj)).trans (agree j hj)⟩
    · intro j hj x
      rcases mem_insert.mp hj with rfl|hj
      · rw [at_i]
        exact fun e => new (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,e.symm⟩))
      rw [eq j hj]
      exact hg.fresh j hj x
    · intro j hj0 k hk0 e
      rcases mem_insert.mp hj0 with rfl|hj <;> rcases mem_insert.mp hk0 with rfl|hk
      · rfl
      · rw [at_i,eq k hk] at e
        exact (out _ hk e).elim
      · rw [at_i,eq j hj] at e
        exact (out _ hj e.symm).elim
      rw [eq j hj,eq k hk] at e
      exact hg.inj hj hk e
    intro j hj0 k hk0 x y hx hy e
    rcases mem_insert.mp hj0 with rfl|hj <;> rcases mem_insert.mp hk0 with rfl|hk
    · rw [at_i] at e
      refine ⟨rfl,?_⟩
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · rfl
      · exact (diff e).elim
      · exact (diff e.symm).elim
      rfl
    · rw [at_i,eq k hk] at e
      exact (avoid x hx (e.symm ▸ old k hk y hy)).elim
    · rw [at_i,eq j hj] at e
      exact (avoid y hy (e ▸ old j hj x hx)).elim
    rw [eq j hj,eq k hk] at e
    exact hg.unique j hj k hk x y hx hy e
end Rainbow.Routes
