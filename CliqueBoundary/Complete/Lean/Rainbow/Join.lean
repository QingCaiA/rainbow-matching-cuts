import Rainbow.SplitForest

/-! Assemble two initial placements, requiring richness only across their
actual branch vertices. The unused values of either map do not interfere. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open scoped Classical
variable {W E V C : Type*} [Fintype W] [Fintype E] {a b : E → W} {c : V → V → C}
  {K : Finset W} {I T P : Finset V} {F : Finset C} {d : ℕ}

omit [Fintype W] in
lemma mem_internal {i : E} : i ∈ internal a b K ↔ a i ∈ K ∧ b i ∈ K := by
  simp [internal]

omit [Fintype W] in
lemma side_end {i : E} {x : W} (hi : i ∈ internal a b K) (e : End a b i x) : x ∈ K := by
  rcases e with rfl|rfl
  · exact (mem_internal.mp hi).1
  exact (mem_internal.mp hi).2

def Done (c : V → V → C) (a b : E → W) (P : Finset V) (F : Finset C) :=
  ∃ (f : W → V) (g : E → V), Function.Injective f ∧ Placed c a b f g univ ∧
    (∀ x, f x ∉ P) ∧ Clear c a b f g (fun _ => P) (fun _ => F) univ

noncomputable def inks [DecidableEq C] (c : V → V → C) (a b : E → W) (f : W → V) (g : E → V) (D : Finset E) :=
  D.image (fun i => c (f (a i)) (g i)) ∪ D.image (fun i => c (f (b i)) (g i))

omit [Fintype W] in
lemma inks_size [DecidableEq C] (c : V → V → C) (a b : E → W) (f : W → V) (g : E → V) (D : Finset E) :
    (inks c a b f g D).card ≤ 2*Fintype.card E := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (card_le_univ D)) (card_image_le.trans (card_le_univ D)))

-- The complement on W must use the caller's equality instance.
theorem join_sides [DecidableEq W] [DecidableEq C] {l r : W → V} {u v : E → V}
    (li : Set.InjOn l ↑K) (ri : Set.InjOn r ↑(Kᶜ))
    (la : ∀ x ∈ K, l x ∈ I) (ra : ∀ x ∈ Kᶜ, r x ∈ T)
    (lp : Placed c a b l u (internal a b K)) (rp : Placed c a b r v (internal a b Kᶜ))
    (lu : ∀ i ∈ internal a b K, u i ∈ I) (rv : ∀ i ∈ internal a b Kᶜ, v i ∈ T)
    (lf : ∀ i ∈ internal a b K, ∀ x, End a b i x → c (l x) (u i) ∉ F)
    (rf : ∀ i ∈ internal a b Kᶜ, ∀ x, End a b i x →
      c (r x) (v i) ∉ F ∪ inks c a b l u (internal a b K))
    (dis : Disjoint I T) (iP : Disjoint I P) (tP : Disjoint T P)
    (cross : ∀ x ∈ K, ∀ y ∈ Kᶜ, Rich c d (l x) (r y))
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card ≤ d) : Done c a b P F := by
  let A := internal a b K
  let B := internal a b Kᶜ
  let f (x : W) := if x ∈ K then l x else r x
  let g (i : E) := if i ∈ A then u i else v i
  have fl (x : W) (hx : x ∈ K) : f x = l x := if_pos hx
  have fr (x : W) (hx : x ∈ Kᶜ) : f x = r x := if_neg (mem_compl.mp hx)
  have gl (i : E) (hi : i ∈ A) : g i = u i := if_pos hi
  have gr (i : E) (hi : i ∈ B) : g i = v i := if_neg fun ha =>
    mem_compl.mp (mem_internal.mp hi).1 (mem_internal.mp ha).1
  have sides (x : W) : x ∈ K ∨ x ∈ Kᶜ := (em (x ∈ K)).imp_right mem_compl.mpr
  have apart {x y : V} (hx : x ∈ I) (hy : y ∈ T) : x ≠ y :=
    fun e => disjoint_left.mp dis hx (e.symm ▸ hy)
  have inj : Function.Injective f := by
    intro x y e
    rcases sides x with hx|hx <;> rcases sides y with hy|hy
    · rw [fl _ hx,fl _ hy] at e
      exact li hx hy e
    · rw [fl _ hx,fr _ hy] at e
      exact (apart (la x hx) (ra y hy) e).elim
    · rw [fr _ hx,fl _ hy] at e
      exact (apart (la y hy) (ra x hx) e.symm).elim
    rw [fr _ hx,fr _ hy] at e
    exact ri hx hy e
  have clear : ∀ x, f x ∉ P := by
    intro x
    rcases sides x with hx|hx
    · rw [fl _ hx]
      exact disjoint_left.mp iP (la _ hx)
    rw [fr _ hx]
    exact disjoint_left.mp tP (ra _ hx)
  have cl (i : E) (hi : i ∈ A) (x : W) (hx : End a b i x) :
      c (f x) (g i) = c (l x) (u i) := by rw [fl _ (side_end hi hx),gl _ hi]
  have cr (i : E) (hi : i ∈ B) (x : W) (hx : End a b i x) :
      c (f x) (g i) = c (r x) (v i) := by rw [fr _ (side_end hi hx),gr _ hi]
  have diff (i : E) (hi : i ∈ A) (j : E) (hj : j ∈ B) (x y : W)
      (hx : End a b i x) (hy : End a b j y) : c (f x) (g i) ≠ c (f y) (g j) := by
    rw [cl _ hi _ hx,cr _ hj _ hy]
    intro e
    refine rf _ hj _ hy (mem_union_right _ ?_)
    rw [← e]
    rcases hx with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem (fun i => c (l (a i)) (u i)) hi)
    exact mem_union_right _ (mem_image_of_mem (fun i => c (l (b i)) (u i)) hi)
  have pre : Placed c a b f g (A ∪ B) := by
    constructor
    · intro i hi x
      rcases mem_union.mp hi with hi|hi <;> rcases sides x with hx|hx
      · rw [gl _ hi,fl _ hx]
        exact lp.fresh _ hi x
      · rw [gl _ hi,fr _ hx]
        exact apart (lu _ hi) (ra _ hx)
      · rw [gr _ hi,fl _ hx]
        exact (apart (la _ hx) (rv _ hi)).symm
      rw [gr _ hi,fr _ hx]
      exact rp.fresh _ hi x
    · intro i hi j hj e
      rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
      · rw [gl _ hi,gl _ hj] at e
        exact lp.inj hi hj e
      · rw [gl _ hi,gr _ hj] at e
        exact (apart (lu _ hi) (rv _ hj) e).elim
      · rw [gr _ hi,gl _ hj] at e
        exact (apart (lu _ hj) (rv _ hi) e.symm).elim
      rw [gr _ hi,gr _ hj] at e
      exact rp.inj hi hj e
    intro i hi j hj x y hx hy e
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · rw [cl _ hi _ hx,cl _ hj _ hy] at e
      exact lp.unique _ hi _ hj _ _ hx hy e
    · exact (diff _ hi _ hj _ _ hx hy e).elim
    · exact (diff _ hj _ hi _ _ hy hx e.symm).elim
    rw [cr _ hi _ hx,cr _ hj _ hy] at e
    exact rp.unique _ hi _ hj _ _ hx hy e
  have free : Clear c a b f g (fun _ => P) (fun _ => F) (A ∪ B) := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · refine ⟨by rw [gl _ hi]; exact disjoint_left.mp iP (lu _ hi),fun x hx => ?_⟩
      rw [cl _ hi _ hx]
      exact lf _ hi _ hx
    refine ⟨by rw [gr _ hi]; exact disjoint_left.mp tP (rv _ hi),fun x hx => ?_⟩
    rw [cr _ hi _ hx]
    exact fun e => rf _ hi _ hx (mem_union_left _ e)
  have rich : ∀ i ∉ A ∪ B, Rich c d (f (a i)) (f (b i)) := by
    intro i hi
    rcases sides (a i) with x|x <;> rcases sides (b i) with y|y
    · exact (hi (mem_union_left _ (mem_internal.mpr ⟨x,y⟩))).elim
    · rw [fl _ x,fr _ y]
      exact cross _ x _ y
    · rw [fr _ x,fl _ y]
      exact flip (cross _ y _ x)
    exact (hi (mem_union_right _ (mem_internal.mpr ⟨x,y⟩))).elim
  obtain ⟨g',p',free',_⟩ := extend_paths pre free rich
    (fun _ _ => by omega) univ (subset_univ _)
  exact ⟨f,g',inj,p',clear,free'⟩

end Rainbow.Routes
