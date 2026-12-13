import Rainbow.Petals

/-! The number of exceptional edges cannot be bounded independently of the core. -/
noncomputable section
open Finset
namespace Rainbow.Routes

open scoped Classical

noncomputable def costAfter {W E : Type*} (a b : E → W) [Fintype E] [Fintype W] (K : Finset W) (D : Finset E) :=
  (internal a b Kᶜ \ D).card

theorem unavoidable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W} {K U : Finset W}
    {D I : Finset E} (wood : Wood a b D) (nonempty : U.Nonempty)
    (out : ∀ x ∈ U, x ∉ K) (inside : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U) :
    I.card < U.card + costAfter a b K D := by
  have less := wood U nonempty (I ∩ D) inter_subset_right (fun _ h => inside _ (mem_inter.mp h).1)
  have sub : I ⊆ (I ∩ D) ∪ (internal a b Kᶜ \ D) := by
    intro i hi
    by_cases e : i ∈ D
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,e⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_internal.mpr
      ⟨mem_compl.mpr (out _ (inside _ hi).1),mem_compl.mpr (out _ (inside _ hi).2)⟩,e⟩)
  exact (card_le_card sub).trans_lt ((card_union_le ..).trans_lt (Nat.add_lt_add_right less _))

namespace Petals
variable {t : ℕ} {L : Finset (Vertex t)} {J : Finset (Edge t)}

private lemma one_hub (wood : Wood (a t) (b t) J) (x : Bool) (out : Sum.inl x ∉ L)
    (tips : ∀ y, Sum.inr y ∉ L) : t ≤ costAfter (a t) (b t) L J := by
  let U : Finset (Vertex t) := insert (.inl x) (univ.image Sum.inr)
  let I := (univ.image (spoke (t := t) x)) ∪ univ.image rim
  have u : U.card ≤ 1+2*t := by
    apply le_trans (card_insert_le ..)
    have h := card_image_le (s := (univ : Finset (Tip t))) (f := (Sum.inr : Tip t → Vertex t))
    simp [Tip] at h
    omega
  have ci : I.card = 3*t := by
    have d : Disjoint (univ.image (spoke (t := t) x)) (univ.image rim) := by
      apply disjoint_left.mpr
      intro u a b
      obtain ⟨y,_,rfl⟩ := mem_image.mp a
      obtain ⟨j,_,e⟩ := mem_image.mp b
      cases e
    unfold I
    rw [card_union_of_disjoint d,card_image_of_injective _ (show Function.Injective
      (spoke (t := t) x) by intro i j e; simpa [spoke] using e),
      card_image_of_injective _ (show Function.Injective (rim (t := t)) by intro i j e; simpa [rim] using e)]
    simp [Tip]
    omega
  have all (y) : Sum.inr y ∈ U := mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have miss (y) (hy : y ∈ U) : y ∉ L := by
    rcases mem_insert.mp hy with rfl|z
    · exact out
    obtain ⟨v,_,rfl⟩ := mem_image.mp z
    exact tips v
  have hit (i) (hi : i ∈ I) : a t i ∈ U ∧ b t i ∈ U := by
    rcases mem_union.mp hi with e|e <;> obtain ⟨j,_,rfl⟩ := mem_image.mp e
    · exact ⟨mem_insert_self ..,all j⟩
    exact ⟨all _,all _⟩
  have k := unavoidable wood (show U.Nonempty from ⟨_,mem_insert_self ..⟩) miss hit
  omega

private lemma two_hubs (wood : Wood (a t) (b t) J) (out : ∀ x, Sum.inl x ∉ L)
    (v : Fin t → Bool) (tips : ∀ j, Sum.inr (j,v j) ∉ L) : t ≤ costAfter (a t) (b t) L J := by
  let f (j : Fin t) : Vertex t := .inr (j,v j)
  let g (p : Bool × Fin t) : Edge t := spoke p.1 (p.2,v p.2)
  let U : Finset (Vertex t) := {Sum.inl true,Sum.inl false} ∪ univ.image f
  let I := insert none (univ.image g)
  have u : U.card ≤ 2+t := (card_union_le ..).trans (Nat.add_le_add
    (by simp) (card_image_le.trans (by simp)))
  have ci : I.card = 1+2*t := by
    have inj : Function.Injective g := by
      rintro ⟨x,y⟩ ⟨z,w⟩ h
      simp [g,spoke] at h
      exact Prod.ext h.1 h.2.1
    unfold I
    rw [card_insert_of_not_mem (by simp [g,spoke]),card_image_of_injective _ inj]
    simp [add_comm]
  have both (x) : Sum.inl x ∈ U := by cases x <;> simp [U]
  have miss (y) (hy : y ∈ U) : y ∉ L := by
    rcases mem_union.mp hy with e|e
    · simp only [mem_insert,mem_singleton] at e
      rcases e with rfl|rfl <;> exact out _
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact tips j
  have hit (i) (hi : i ∈ I) : a t i ∈ U ∧ b t i ∈ U := by
    rcases mem_insert.mp hi with rfl|e
    · exact ⟨both _,both _⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact ⟨both _,mem_union_right _ (mem_image_of_mem f (mem_univ j.2))⟩
  have k := unavoidable wood (show U.Nonempty from ⟨_,both true⟩) miss hit
  omega

theorem required (ind : ∀ i, a t i ∈ L → b t i ∉ L) (wood : Wood (a t) (b t) J) :
    t ≤ costAfter (a t) (b t) L J := by
  by_cases h : Sum.inl false ∈ L
  · exact one_hub wood true (ind none h) (fun y => ind (spoke false y) h)
  by_cases k : Sum.inl true ∈ L
  · exact one_hub wood false h (fun y => ind (spoke true y) k)
  have ex (j : Fin t) : ∃ z, Sum.inr (j,z) ∉ L := by
    by_cases e : Sum.inr (j,false) ∈ L
    · exact ⟨true,ind (rim j) e⟩
    exact ⟨false,e⟩
  choose v hv using ex
  exact two_hubs wood (by rintro (_|_); exact h; exact k) v hv

theorem exact_cost (t : ℕ) : costAfter (a t) (b t) (K t) (D t) = t := by
  have min := required (cut t).indep (cut t).forest
  have upper : costAfter (a t) (b t) (K t) (D t) ≤ t := by
    unfold costAfter
    apply le_trans _ ((card_image_le (s := univ) (f := rim (t := t))).trans (by simp : _ ≤ t))
    apply card_le_card
    intro i hi
    obtain ⟨l,n⟩ := others hi
    rcases i with _|⟨(_|_),y⟩|j
    · exact (l (mem_singleton_self _)).elim
    · exact (l (mem_singleton_self _)).elim
    · exact (n (mem_image_of_mem (spoke true) (mem_univ y))).elim
    exact mem_image_of_mem rim (mem_univ j)
  omega

theorem no_one (h : 2 ≤ t) : ¬ ∃ L J, Almost (a t) (b t) L J := by
  rintro ⟨L,J,r⟩
  exact not_le_of_gt h ((required r.indep r.forest).trans r.extra)

theorem first_gap : Fintype.card (Vertex 2) = 6 ∧ Simple (a 2) (b 2) ∧
    Crown.Feasible (a 2) (b 2) ∧ Persistent (a 2) (b 2) ∧
    ¬ ∃ L J, Almost (a 2) (b 2) L J :=
  ⟨(counts 2).1,simple 2,fit 2,survives 2,no_one le_rfl⟩

end Petals
end Rainbow.Routes
