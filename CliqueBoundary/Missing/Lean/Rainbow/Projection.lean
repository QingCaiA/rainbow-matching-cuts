import Rainbow.Pruning

/-! Project colours on the subdivided graph to edge sets of the multigraph. -/
noncomputable section
namespace Rainbow.Crown
open Finset Routes
open scoped Classical
variable {W E V C : Type*} {a b : E → W} {c : V → V → C} {f : W ⊕ E → V}

structure Drawing (a b : E → W) (c : V → V → C) (f : W ⊕ E → V) : Prop where
  inj : Function.Injective f
  fresh : ∀ i j x y, End a b i x → End a b j y →
    c (f (.inl x)) (f (.inr i)) = c (f (.inl y)) (f (.inr j)) → i = j ∧ x = y

theorem drawing [Fintype W] [Fintype E] (h : Graph.Copy c univ (Adj a b)) :
    ∃ f, Drawing a b c f := by
  obtain ⟨g,hg,p⟩ := h
  refine ⟨g,fun _ _ e => hg (mem_univ _) (mem_univ _) e,?_⟩
  intro i j x y hx hy e
  rcases p (.inl x) (mem_univ _) (.inr i) (mem_univ _) hx
    (.inl y) (mem_univ _) (.inr j) (mem_univ _) hy e with z|z
  · exact ⟨Sum.inr.inj z.2,Sum.inl.inj z.1⟩
  cases z.1

/-- Both halves of every selected edge must fit in the palette on the union.
The condition on X need only hold at the incident vertices. -/
theorem Drawing.wood (p : Drawing a b c f) (ne : ∀ i, a i ≠ b i)
    {X : V → Prop} (sparse : SparsePalette c X) {D : E → Prop}
    (inside : ∀ i, D i → X (f (.inl (a i))) ∧ X (f (.inl (b i))) ∧ X (f (.inr i))) :
    Wood a b D := by
  intro U hu J good
  rcases J.eq_empty_or_nonempty with rfl|hj
  · simpa using (show 0 < U.card from card_pos.mpr hu)
  let L := (J.image a ∪ J.image b).image (fun x => f (.inl x))
  let T := L ∪ J.image (fun i => f (.inr i))
  have cost : T.card ≤ U.card + J.card := by
    have sub : J.image a ∪ J.image b ⊆ U := by
      apply union_subset
      · exact image_subset_iff.mpr fun i hi => (good i hi).2.1
      exact image_subset_iff.mpr fun i hi => (good i hi).2.2
    exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (card_le_card sub)) card_image_le)
  have m (i : E) (hi : i ∈ J) : f (.inr i) ∈ T :=
    mem_union_right _ (mem_image_of_mem _ hi)
  have l (i : E) (hi : i ∈ J) : f (.inl (a i)) ∈ T :=
    mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ hi)))
  have r (i : E) (hi : i ∈ J) : f (.inl (b i)) ∈ T :=
    mem_union_left _ (mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ hi)))
  obtain ⟨k,hk⟩ := hj
  have cover (x) (hx : x ∈ T) : X x := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      rcases mem_union.mp hy with u|u
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp u
        exact (inside i (good i hi).1).1
      obtain ⟨i,hi,rfl⟩ := mem_image.mp u
      exact (inside i (good i hi).1).2.1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (inside i (good i hi).1).2.2
  obtain ⟨P,lim,hit⟩ := sparse T ⟨_,m k hk⟩ cover
  let g (i : E) := c (f (.inl (a i))) (f (.inr i))
  let h (i : E) := c (f (.inl (b i))) (f (.inr i))
  have out (x : W) (i : E) : f (.inl x) ≠ f (.inr i) := fun e => by cases p.inj e
  have paid : J.image g ∪ J.image h ⊆ P :=
    union_subset (image_subset_iff.mpr fun i hi => hit _ (l i hi) _ (m i hi) (out _ _))
      (image_subset_iff.mpr fun i hi => hit _ (r i hi) _ (m i hi) (out _ _))
  have separate : Disjoint (J.image g) (J.image h) := by
    rw [disjoint_left]
    intro t ht hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨j,_,eq⟩ := mem_image.mp hu
    obtain ⟨rfl,e⟩ := p.fresh i j (a i) (b j) (.inl rfl) (.inr rfl) eq.symm
    exact ne i e
  have ig : Function.Injective g := fun i j eq =>
    (p.fresh i j (a i) (a j) (.inl rfl) (.inl rfl) eq).1
  have ih : Function.Injective h := fun i j eq =>
    (p.fresh i j (b i) (b j) (.inr rfl) (.inr rfl) eq).1
  have count := (card_le_card paid).trans_lt lim
  rw [card_union_of_disjoint separate,card_image_of_injective _ ig,
    card_image_of_injective _ ih] at count
  omega

theorem necessary [Fintype W] [Fintype E] (ne : ∀ i, a i ≠ b i)
    {Y : V → Prop} (sym : ∀ x y, c x y = c y x) (host : Twins c Y)
    (copy : Graph.Copy c univ (Adj a b)) : Feasible a b := by
  obtain ⟨g,p⟩ := drawing copy
  let I (x : W) := Y (g (.inl x))
  let M (i : E) := ¬ I (a i) ∧ ¬ I (b i) ∧ Y (g (.inr i))
  have out (x : W) (i : E) : g (.inl x) ≠ g (.inr i) := fun e => by cases p.inj e
  refine ⟨I,M,?_,fun _ h => ⟨h.1,h.2.1⟩,?_,p.wood ne host.2 ?_⟩
  · intro i u v
    apply ne i
    have eq := host.1 _ _ _ u v (out _ i).symm (out _ i).symm
    rw [sym,sym (g (.inr i))] at eq
    exact (p.fresh i i _ _ (.inl rfl) (.inr rfl) eq).2
  · intro i j x u v hi hj
    exact (p.fresh i j x x hi hj (host.1 _ _ _ u.2.2 v.2.2 (out x i) (out x j))).1
  rintro i ⟨u,v,h⟩
  exact ⟨u,v,fun e => h ⟨u,v,e⟩⟩

end Rainbow.Crown
