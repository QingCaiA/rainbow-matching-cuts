import Rainbow.Join

/-! Changing the side of one endpoint of the exceptional edge.
Parallel edges need to be excluded only on the resulting star. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open scoped Classical

variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W} {K : Finset W} {D : Finset E}

/-- More generally, any number of exceptions sharing one endpoint can
be removed at once if its edges into the independent set are simple. -/
theorem move_star (ind : ∀ i, a i ∈ K → b i ∉ K) (wood : Wood a b D)
    (ne : ∀ i, a i ≠ b i) (x : W)
    (cover : ∀ i ∈ internal a b Kᶜ \ D, End a b i x)
    (localSimple : ∀ i ∈ internal a b (insert x K), ∀ j ∈ internal a b (insert x K),
      (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j) :
    Wood a b (internal a b (insert x K)) ∧ Wood a b (internal a b (insert x K)ᶜ) := by
  constructor
  · intro U pos I sub inside
    rcases I.eq_empty_or_nonempty with rfl|⟨k,hk⟩
    · simpa using card_pos.mpr pos
    let leaf (i : E) := if a i = x then b i else a i
    have ends (i : E) (hi : i ∈ I) :
        (a i = x ∧ b i = leaf i) ∨ (b i = x ∧ a i = leaf i) := by
      obtain ⟨l,r⟩ := mem_internal.mp (sub hi)
      by_cases e : a i = x
      · exact .inl ⟨e,(if_pos e).symm⟩
      have m := (mem_insert.mp l).resolve_left e
      exact .inr ⟨(mem_insert.mp r).resolve_right (ind i m),(if_neg e).symm⟩
    have inj : Set.InjOn leaf ↑I := by
      intro i hi j hj eq
      apply localSimple i (sub hi) j (sub hj)
      rcases ends i hi with ⟨l,r⟩|⟨l,r⟩ <;>
        rcases ends j hj with ⟨p,q⟩|⟨p,q⟩ <;> simp only [l,r,p,q,eq] <;> simp
    have within : I.image leaf ⊆ U.erase x := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rcases ends i hi with ⟨l,r⟩|⟨l,r⟩
      · exact mem_erase.mpr ⟨fun e => ne i (l.trans (r.trans e).symm),r ▸ (inside i hi).2⟩
      exact mem_erase.mpr ⟨fun e => ne i ((r.trans e).trans l.symm),r ▸ (inside i hi).1⟩
    have hub : x ∈ U := by
      rcases ends k hk with ⟨l,_⟩|⟨l,_⟩
      · exact l ▸ (inside k hk).1
      exact l ▸ (inside k hk).2
    rw [← card_image_of_injOn inj]
    exact lt_of_le_of_lt (card_le_card within) (card_lt_card (erase_ssubset hub))
  intro U pos I sub inside
  refine wood U pos I ?_ inside
  intro i hi
  obtain ⟨l,r⟩ := mem_internal.mp (sub hi)
  have left := not_or.mp (mt mem_insert.mpr (mem_compl.mp l))
  have right := not_or.mp (mt mem_insert.mpr (mem_compl.mp r))
  by_contra h
  have ex := cover i (mem_sdiff.mpr
    ⟨mem_internal.mpr ⟨mem_compl.mpr left.2,mem_compl.mpr right.2⟩,h⟩)
  exact ex.elim (fun e => left.1 e.symm) (fun e => right.1 e.symm)

/-- Only one endpoint of the exceptional edge has to be eligible. -/
theorem Almost.change_local (cut : Almost a b K D) (ne : ∀ i, a i ≠ b i)
    (eligible : ∀ e ∈ internal a b Kᶜ \ D, ∃ x, End a b e x ∧
      ∀ i ∈ internal a b (insert x K), ∀ j ∈ internal a b (insert x K),
        (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j) :
    ∃ A : Finset W, Wood a b (internal a b A) ∧ Wood a b (internal a b Aᶜ) := by
  rcases (internal a b Kᶜ \ D).eq_empty_or_nonempty with none|⟨e,he⟩
  · refine ⟨K,?_,?_⟩
    · intro U pos I sub _
      rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · simpa using card_pos.mpr pos
      exact (cut.indep i (mem_internal.mp (sub hi)).1 (mem_internal.mp (sub hi)).2).elim
    intro U pos I sub inside
    exact cut.forest U pos I (sub.trans (sdiff_eq_empty_iff_subset.mp none)) inside
  obtain ⟨x,hit,simple⟩ := eligible e he
  refine ⟨insert x K,move_star cut.indep cut.forest ne x ?_ simple⟩
  intro i hi
  rw [card_le_one.mp cut.extra i hi e he]
  exact hit

theorem Almost.change (cut : Almost a b K D) (ne : ∀ i, a i ≠ b i)
    (simple : ∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j) :
    ∃ A : Finset W, Wood a b (internal a b A) ∧ Wood a b (internal a b Aᶜ) :=
  cut.change_local ne (fun e _ => ⟨a e,.inl rfl,fun i _ j _ => simple i j⟩)

end Rainbow.Routes
