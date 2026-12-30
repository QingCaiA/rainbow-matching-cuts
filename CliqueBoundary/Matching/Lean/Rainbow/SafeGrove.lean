import Rainbow.Shielded
import Rainbow.PruneRisk

/-! A forest with simultaneously replaceable paths. Adapted from Rainbow.Spokes. -/
noncomputable section
open Finset
namespace Rainbow.Routes.Shielded
open Book
open scoped Classical
variable {W E V C X : Type*} {a b : E → W} {D : Finset E}
    {c : V → V → C} {l : V → C} {T U : Finset V} {h s : ℕ}

private def spokeHalf (a b : E → W) (D : Finset E) (u v : W ⊕ E) : Prop :=
  Sum.elim (fun x => Sum.elim (fun _ => False) (fun i => i ∈ D ∧ End a b i x) v)
    (fun i => Sum.elim (fun x => i ∈ D ∧ End a b i x) (fun _ => False) v) u

private def spokeThin (G : X → X → Prop) :=
  ∀ U : Finset X, U.Nonempty → ∃ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G x y → G x z → y = z

private theorem spokeLeaf [Fintype W] (wood : Wood a b D) (ne : ∀ i, a i ≠ b i) :
    spokeThin (spokeHalf a b D) := by
  intro U pos
  by_contra! bad
  let L := univ.filter (fun x : W => Sum.inl x ∈ U)
  let J := D.filter (fun i => Sum.inr i ∈ U)
  have left (x : W) : x ∈ L ↔ Sum.inl x ∈ U := by simp [L]
  have right (i : E) : i ∈ J ↔ i ∈ D ∧ Sum.inr i ∈ U := mem_filter
  have live : L.Nonempty := by
    obtain ⟨x|i,hx⟩ := pos
    · exact ⟨x,(left x).mpr hx⟩
    obtain ⟨y|j,hy,_,_,e,_⟩ := bad _ hx
    · exact ⟨y,(left y).mpr hy⟩
    exact False.elim e
  have inside (i : E) (hi : i ∈ J) : a i ∈ L ∧ b i ∈ L := by
    obtain ⟨y|j,hy,z|k,hz,e,f,diff⟩ := bad _ ((right i).mp hi).2
    · have yz : y ≠ z := fun eq => diff (congrArg Sum.inl eq)
      change i ∈ D ∧ End a b i y at e
      change i ∈ D ∧ End a b i z at f
      replace hy := (left y).mpr hy
      replace hz := (left z).mpr hz
      rcases e.2 with rfl|rfl <;> rcases f.2 with rfl|rfl
      · exact (yz rfl).elim
      · exact ⟨hy,hz⟩
      · exact ⟨hz,hy⟩
      exact (yz rfl).elim
    · exact False.elim f
    · exact False.elim e
    exact False.elim e
  have two (x : W) (hx : x ∈ L) : 2 ≤ (J.filter (fun i => End a b i x)).card := by
    obtain ⟨y|j,hy,z|k,hz,e,f,diff⟩ := bad _ ((left x).mp hx)
    · exact False.elim e
    · exact False.elim e
    · exact False.elim f
    change j ∈ D ∧ End a b j x at e
    change k ∈ D ∧ End a b k x at f
    exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨(right j).mpr ⟨e.1,hy⟩,e.2⟩,
      k,mem_filter.mpr ⟨(right k).mpr ⟨f.1,hz⟩,f.2⟩,fun eq => diff (congrArg Sum.inr eq)⟩
  have ends (i : E) (hi : i ∈ J) : (L.filter (End a b i)).card = 2 := by
    have pair : L.filter (End a b i) = {a i, b i} := by
      ext x
      simp only [mem_filter,End,mem_insert,mem_singleton]
      exact ⟨fun z => z.2, fun z => ⟨by
        rcases z with rfl | rfl
        · exact (inside i hi).1
        exact (inside i hi).2,z⟩⟩
    simp [pair,ne i]
  have lo := sum_le_sum two
  have up := sum_congr (s₁ := J) (s₂ := J) rfl ends
  simp only [card_filter] at lo up
  rw [sum_comm (s := L) (t := J)] at lo
  rw [up,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at lo
  have := wood L live J (filter_subset _ _) inside
  omega

variable [DecidableEq V] [DecidableEq C]

/-- Reserve an additional star while placing a subdivided forest.
The centre is prescribed before the embedding. -/
theorem safe_grove {F : Finset C} [Fintype W] [Fintype E] [Fintype C] {z : V}
    {S : Finset V} {b₀ : ℕ}
    (revise : ∀ x ∈ T, count T (clash c S h z x) ≤ b₀) (err : h*b₀ ≤ s)
    (sym : ∀ x y, c x y = c y x) (cap : ∀ i, mass c T {i} ≤ 2*(s*s))
    (slope : ∀ x ∈ T, mass c (insert z T) {c z x} ≤ 2*s) (out : z ∉ T)
    (wood : Wood a b D) (ne : ∀ i, a i ≠ b i)
    (size : Fintype.card W + 3*Fintype.card E + F.card + 3 ≤ h)
    (big : cost h * s ≤ T.card) (pos : 1 ≤ s) :
    ∃ (f : W → V) (g : E → V), (∀ x, f x ∈ T) ∧ Function.Injective f ∧
      Placed c a b f g D ∧ (∀ i ∈ D, g i ∈ T) ∧
      (∀ x y, x ≠ y → Replaceable c S h (f x) (f y) z) ∧
      (∀ x, c z (f x) ∉ F) ∧ (∀ i ∈ D, ∀ x, End a b i x → c (f x) (g i) ∉ F) ∧
      Function.Injective (fun x => c z (f x)) ∧
      ∀ i ∈ D, ∀ x, End a b i x → ∀ y, c (f x) (g i) ≠ c z (f y) := by
  have symm : ∀ x y, spokeHalf a b D x y → spokeHalf a b D y x := by
    rintro (x|i) (y|j) hxy <;> exact hxy
  have irr : ∀ x, ¬ spokeHalf a b D x x := by rintro (x|i) hxy <;> exact hxy
  have fib (i : C) : count T (fun y => c z y = i) ≤ s := by
    by_cases ex : ∃ y ∈ T, c z y = i
    · obtain ⟨y,hy,rfl⟩ := ex
      apply le_trans _ (degree_bound sym (mem_insert_self z T) (slope y hy))
      apply card_le_card
      intro x hx
      obtain ⟨tx,e⟩ := mem_sel.mp hx
      exact mem_nbr.mpr ⟨mem_insert_of_mem tx,fun eq => out (eq.symm ▸ tx),mem_singleton.mpr e⟩
    have emp : sel T (fun y => c z y = i) = ∅ := by
      ext y
      simp only [mem_sel,Finset.not_mem_empty,iff_false]
      exact fun hy => ex ⟨y,hy⟩
    simp [count,emp]
  have diag (y : V) (hy : y ∈ T) : (nbr c T {c z y} y).card ≤ s :=
    degree_bound sym hy ((mass_mono (subset_insert z T) (Subset.refl _)).trans (slope y hy))
  obtain ⟨m,inside,mon,lab,apart,avoid,clear,safe,uniq⟩ := labelled_forest (F := F) symm irr (spokeLeaf wood ne)
    (fun _ _ e => Fragile.swap e) revise sym
    cap fib diag err (by rw [Fintype.card_sum]; omega) big pos
  refine ⟨fun x => m (.inl x),fun i => m (.inr i),fun x => inside _,
    fun _ _ e => Sum.inl.inj (mon e),⟨?_,?_,?_⟩,fun _ _ => inside _,?_,
    fun _ => avoid _,fun i hi x hx => clear (.inl x) (.inr i) ⟨hi,hx⟩,
    fun _ _ e => Sum.inl.inj (lab e),?_⟩
  · intro i _ x e; cases mon e
  · exact fun _ _ _ _ e => Sum.inr.inj (mon e)
  · intro i hi j hj x y hx hy e
    rcases uniq (.inl x) (.inr i) ⟨hi,hx⟩ (.inl y) (.inr j) ⟨hj,hy⟩ e with p|p
    · exact ⟨Sum.inr.inj p.2,Sum.inl.inj p.1⟩
    cases p.1
  · intro x y xy
    have xz : m (.inl x) ≠ z := fun eq => out (eq ▸ inside _)
    have yz : m (.inl y) ≠ z := fun eq => out (eq ▸ inside _)
    have ab : (Sum.inl x : W ⊕ E) ≠ .inl y := fun e => xy (Sum.inl.inj e)
    by_contra missed
    exact apart _ _ ab ⟨xz,yz,fun e => ab (lab ((sym _ _).trans (e.trans (sym _ _)))),missed⟩
  exact fun i hi x hx y => safe (.inl x) (.inr i) ⟨hi,hx⟩ (.inl y)

end Rainbow.Routes.Shielded
