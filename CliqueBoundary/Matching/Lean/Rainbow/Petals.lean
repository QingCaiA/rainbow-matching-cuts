import Rainbow.Classes

/-! t copies of K4 sharing precisely their common edge. -/
noncomputable section
open Finset
namespace Rainbow.Routes.Petals
open scoped Classical

abbrev Tip (t : ℕ) := Fin t × Bool
abbrev Vertex (t : ℕ) := Bool ⊕ Tip t
abbrev Edge (t : ℕ) := Option ((Bool × Tip t) ⊕ Fin t)
variable {t : ℕ}

noncomputable def spoke (i : Bool) (y : Tip t) : Edge t := some (.inl (i,y))
noncomputable def rim (i : Fin t) : Edge t := some (.inr i)
noncomputable def a (t : ℕ) (i : Edge t) : Vertex t :=
  i.elim (.inl false) (Sum.elim (fun p => .inl p.1) (fun j => .inr (j,false)))
noncomputable def b (t : ℕ) (i : Edge t) : Vertex t :=
  i.elim (.inl true) (Sum.elim (fun p => .inr p.2) (fun j => .inr (j,true)))

theorem ne (t) : ∀ i, a t i ≠ b t i := by
  rintro (_|⟨x,y⟩|i) <;> simp [a,b,Option.elim]

theorem simple (t) : Simple (a t) (b t) := by
  rintro (_|⟨x,y⟩|i) (_|⟨z,w⟩|j) h <;> simp [a,b,Option.elim] at h ⊢ <;> exact h

theorem cone (t) : UniversalPoint (a t) (b t) (.inl false) := by
  rintro ((_|_)|y) h
  · contradiction
  · exact ⟨none,.inl rfl,.inr rfl⟩
  exact ⟨spoke false y,.inl rfl,.inr rfl⟩

theorem counts (t) :
    Fintype.card (Vertex t) = 2+2*t ∧ Fintype.card (Edge t) = 1+5*t := by
  simp [Vertex,Edge,Tip,Fintype.card_sum]
  omega

noncomputable def K (t : ℕ) : Finset (Vertex t) := {.inl false}
noncomputable def D (t : ℕ) : Finset (Edge t) := univ.image (spoke true)

lemma others {W E : Type*} [Fintype W] [Fintype E] {f g : E → W}
    {U : Finset W} {J : Finset E} {i : E} (h : i ∈ internal f g Uᶜ \ J) :
    f i ∉ U ∧ i ∉ J :=
  ⟨mem_compl.mp (mem_internal.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩

theorem cut (t) : MatchingCut (a t) (b t) (K t) (D t) := by
  have alone (i) (l : a t i ∉ K t) (n : i ∉ D t) :
      ∃ j, i = rim j := by
    rcases i with _|⟨x,y⟩|j
    · exact (l (mem_singleton_self _)).elim
    · cases x
      · exact (l (mem_singleton_self _)).elim
      exact (n (mem_image_of_mem (spoke true) (mem_univ y))).elim
    exact ⟨j,rfl⟩
  constructor
  · rintro (_|⟨x,y⟩|i) _ <;> simp [K,b,Option.elim]
  · intro i hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hi
    simp [mem_internal,K,a,b,spoke,Option.elim]
  · intro U pos J sub ends
    rcases J.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simpa using card_pos.mpr pos
    have head (j) (hj : j ∈ J) : a t j = .inl true := by
      obtain ⟨_,_,rfl⟩ := mem_image.mp (sub hj)
      rfl
    have inj : Set.InjOn (b t) ↑J := fun j l k g e =>
      simple t j k (.inl ⟨(head _ l).trans (head _ g).symm,e⟩)
    have sub' : J.image (b t) ⊆ U.erase (.inl true) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨fun e => ne t j ((head j hj).trans e.symm),(ends j hj).2⟩
    rw [← card_image_of_injOn inj]
    exact (card_le_card sub').trans_lt (card_lt_card (erase_ssubset (head _ hi ▸ (ends _ hi).1)))
  intro i hi j hj x l g
  obtain ⟨u,rfl⟩ := alone i (others hi).1 (others hi).2
  obtain ⟨v,rfl⟩ := alone j (others hj).1 (others hj).2
  simp only [End,a,b,rim,Option.elim] at l g
  rcases l with rfl|rfl <;> simp at g <;> rw [g]

theorem fit (t) : Crown.Feasible (a t) (b t) :=
  cut_form.mpr ⟨_,_,cut t⟩

theorem survives (t) : Persistent (a t) (b t) :=
  (cone_classification (ne t) (simple t) (cone t)).1.mpr (fit t)

theorem order (t) (p : 3 ≤ t) : Middle (Adj (a t) (b t)) := by
  apply (survives t).middle (ne t) (U := univ) ⟨.inl false,mem_univ _⟩ univ
    (fun _ _ => ⟨mem_univ _,mem_univ _⟩)
  rw [card_univ,card_univ,(counts t).1,(counts t).2]
  omega

end Rainbow.Routes.Petals
