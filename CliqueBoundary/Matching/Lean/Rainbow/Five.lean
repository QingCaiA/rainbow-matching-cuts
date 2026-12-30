import Rainbow.Change

/-! Small simple cores. The assumption of a missing pair is used
only at five vertices, to obtain an independent set of size two. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open scoped Classical

variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}

/- Both orientations of every selected edge, together with all the
diagonal pairs, inject into the ordered pairs of the support. -/
omit [Fintype W] [Fintype E] in
private theorem support_bound (ne : ∀ i, a i ≠ b i)
    (simple : ∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j)
    {U : Finset W} {J : Finset E} (inside : ∀ i ∈ J, a i ∈ U ∧ b i ∈ U) :
    2*J.card + U.card ≤ U.card*U.card := by
  let f (p : E × Bool) := if p.2 then (a p.1,b p.1) else (b p.1,a p.1)
  let g (x : W) := (x,x)
  let O := (J ×ˢ (univ : Finset Bool)).image f
  have inj : Function.Injective f := by
    rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h <;> simp [f] at h
    · rw [simple i j (.inl ⟨h.2,h.1⟩)]
    · have := simple i j (.inr ⟨h.2,h.1⟩)
      subst j
      exact (ne i h.2).elim
    · have := simple i j (.inr h)
      subst j
      exact (ne i h.1).elim
    rw [simple i j (.inl h)]
  have dis : Disjoint O (U.image g) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨⟨i,_|_⟩,_,rfl⟩ := mem_image.mp hp <;>
      obtain ⟨x,_,hx⟩ := mem_image.mp hq <;> simp [g,f] at hx
    · exact ne i (hx.2.symm.trans hx.1)
    exact ne i (hx.1.symm.trans hx.2)
  have sub : O ∪ U.image g ⊆ U ×ˢ U := by
    intro p hp
    rcases mem_union.mp hp with l|r
    · obtain ⟨⟨i,_|_⟩,hi,rfl⟩ := mem_image.mp l <;>
        obtain ⟨u,v⟩ := inside i (mem_product.mp hi).1 <;> simp [f,u,v]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp r
    exact mem_product.mpr ⟨hx,hx⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis,card_product,card_image_of_injective _
    (show Function.Injective g from fun _ _ h => (Prod.mk.inj h).1)] at bound
  unfold O at bound
  rw [card_image_of_injective _ inj,card_product] at bound
  simpa [mul_comm] using bound

theorem three_left (ne : ∀ i, a i ≠ b i)
    (simple : ∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j)
    (K : Finset W) (indep : ∀ i, a i ∈ K → b i ∉ K) (small : Kᶜ.card ≤ 3) :
    ∃ D : Finset E, Almost a b K D := by
  let I := internal a b Kᶜ
  have few : I.card ≤ 3 := by
    have x := support_bound ne simple (U := Kᶜ) (J := I) (fun _ hi => mem_internal.mp hi)
    have := Nat.mul_le_mul_right Kᶜ.card small
    omega
  obtain ⟨D,sub,size⟩ := exists_subset_card_eq (min_le_left I.card 2)
  refine ⟨D,indep,sub,?_,?_⟩
  · intro U pos J sj endpoints
    have limit := (card_le_card sj).trans (size.le.trans (min_le_right ..))
    have count := support_bound ne simple endpoints
    have := card_pos.mpr pos
    rcases le_or_gt U.card 2 with low|high
    · have := Nat.mul_le_mul_right U.card low
      omega
    exact lt_of_le_of_lt limit high
  change (I \ D).card ≤ 1
  have := card_sdiff_add_card_eq_card sub
  omega

theorem through_five (ne : ∀ i, a i ≠ b i)
    (simple : ∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j)
    (small : Fintype.card W ≤ 5)
    (gap : Fintype.card W = 5 → ∃ x y : W, x ≠ y ∧ ∀ i,
      ¬ ((a i = x ∧ b i = y) ∨ (a i = y ∧ b i = x))) :
    ∃ (K : Finset W) (D : Finset E), Almost a b K D := by
  by_cases five : Fintype.card W = 5
  · obtain ⟨x,y,diff,miss⟩ := gap five
    refine ⟨{x,y},three_left ne simple _ ?_ ?_⟩
    · intro i l r
      simp only [mem_insert,mem_singleton] at l r
      rcases l with l|l <;> rcases r with r|r
      · exact ne i (l.trans r.symm)
      · exact miss i (.inl ⟨l,r⟩)
      · exact miss i (.inr ⟨l,r⟩)
      exact ne i (l.trans r.symm)
    simp [card_compl,diff,five]
  rcases (univ : Finset W).eq_empty_or_nonempty with empty|⟨x,_⟩
  · refine ⟨∅,three_left ne simple _ (by simp) (by simp [empty])⟩
  refine ⟨{x},three_left ne simple _ ?_ ?_⟩
  · intro i l r
    exact ne i ((mem_singleton.mp l).trans (mem_singleton.mp r).symm)
  rw [card_compl,card_singleton]
  omega

end Rainbow.Routes
