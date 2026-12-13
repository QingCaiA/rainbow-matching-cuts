import Rainbow.SplitForest

/-! Join a triangle to an arbitrary independent set. The first three edges
are 02, 12 and 01. Every other edge goes from the triangle to the set. -/
noncomputable section
open Finset
namespace Rainbow.Routes.Examples
open scoped Classical

abbrev Vertex (t : ℕ) := Fin 3 ⊕ Fin t
abbrev Edge (t : ℕ) := Fin 3 ⊕ (Fin 3 × Fin t)

noncomputable def first (i : Fin 3) : Fin 3 := if i = 2 then 0 else i
noncomputable def last (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

noncomputable def a (t : ℕ) : Edge t → Vertex t :=
  Sum.elim (fun i => .inl (first i)) (fun p => .inl p.1)

noncomputable def b (t : ℕ) : Edge t → Vertex t :=
  Sum.elim (fun i => .inl (last i)) (fun p => .inr p.2)

noncomputable def K (t : ℕ) : Finset (Vertex t) := univ.image Sum.inr
noncomputable def D (t : ℕ) : Finset (Edge t) := {.inl 0,.inl 1}

theorem distinct (t : ℕ) : ∀ i, a t i ≠ b t i := by
  rintro (i|i) h
  · exact (show ∀ i, first i ≠ last i by decide) i (Sum.inl.inj h)
  cases h

theorem simple (t : ℕ) : ∀ i j, (a t i = a t j ∧ b t i = b t j) ∨
    (a t i = b t j ∧ b t i = a t j) → i = j := by
  have tri : ∀ i j, (first i = first j ∧ last i = last j) ∨
      (first i = last j ∧ last i = first j) → i = j := by decide
  rintro (i|⟨x,y⟩) (j|⟨z,w⟩) h <;> simp only [a,b,Sum.elim_inl,Sum.elim_inr,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,and_false,false_and,or_false] at h ⊢
  · exact tri i j h
  exact Prod.ext h.1 h.2

theorem independent (t : ℕ) (i : Edge t) (mem : a t i ∈ K t) : b t i ∉ K t := by
  cases i <;> simp [a,K] at mem

/-- This identifies the underlying graph, including K₄ and K₅ minus one edge. -/
theorem join (t : ℕ) (x y : Vertex t) :
    (∃ i, (a t i = x ∧ b t i = y) ∨ (a t i = y ∧ b t i = x)) ↔
      x ≠ y ∧ ¬ (x ∈ K t ∧ y ∈ K t) := by
  constructor
  · rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨distinct t i,fun h => independent t i h.1 h.2⟩
    exact ⟨(distinct t i).symm,fun h => independent t i h.2 h.1⟩
  rintro ⟨ne,out⟩
  rcases x with x|x <;> rcases y with y|y
  · have tri : ∀ u v : Fin 3, u ≠ v → ∃ i,
        (first i = u ∧ last i = v) ∨ (first i = v ∧ last i = u) := by decide
    obtain ⟨i,h⟩ := tri x y (fun e => ne (congrArg Sum.inl e))
    exact ⟨.inl i,by simpa only [a,b,Sum.elim_inl,Sum.inl.injEq] using h⟩
  · exact ⟨.inr (x,y),.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.inr (y,x),.inr ⟨rfl,rfl⟩⟩
  simp [K] at out

theorem odd (t : ℕ) : ¬ ∃ c : Vertex t → Bool, ∀ i, c (a t i) ≠ c (b t i) := by
  rintro ⟨c,h⟩
  have bad : ∀ x y z : Bool, x ≠ z → y ≠ z → x ≠ y → False := by decide
  exact bad (c (.inl 0)) (c (.inl 1)) (c (.inl 2)) (h (.inl 0)) (h (.inl 1)) (h (.inl 2))

theorem path (t : ℕ) : Wood (a t) (b t) (D t) := by
  intro U pos J sub hit
  rcases J.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · simpa using card_pos.mpr pos
  have hub (i : Edge t) (hi : i ∈ J) : b t i = .inl 2 := by
    rcases mem_insert.mp (sub hi) with rfl|hi'
    · rfl
    rw [mem_singleton.mp hi']
    rfl
  have inj : Set.InjOn (a t) ↑J := by
    intro i hi k hk eq
    exact simple t i k (.inl ⟨eq,(hub i hi).trans (hub k hk).symm⟩)
  have small : J.image (a t) ⊆ U.erase (.inl 2) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨fun e => distinct t i (e.trans (hub i hi).symm),(hit i hi).1⟩
  have inU : Sum.inl 2 ∈ U := hub j hj ▸ (hit j hj).2
  rw [← card_image_of_injOn inj]
  exact lt_of_le_of_lt (card_le_card small) (card_lt_card (erase_ssubset inU))

private theorem inner {W E : Type*} [Fintype E] {l r : E → W} {U : Finset W} {i : E}
    (left : l i ∈ U) (right : r i ∈ U) : i ∈ internal l r U :=
  mem_filter.mpr ⟨mem_univ _,left,right⟩

private theorem certify {W E : Type*} [Fintype W] [Fintype E]
    {l r : E → W} {J : Finset W} {L : Finset E}
    (ind : ∀ i, l i ∈ J → r i ∉ J) (wood : Wood l r L)
    (sub : ∀ i ∈ L, l i ∉ J ∧ r i ∉ J)
    (z : E) (extra : ∀ i, l i ∉ J → r i ∉ J → i ∉ L → i = z) :
    Almost l r J L := by
  refine ⟨ind,fun i hi => inner (mem_compl.mpr (sub i hi).1) (mem_compl.mpr (sub i hi).2),
    wood,?_⟩
  apply le_trans _ (card_singleton z).le
  apply card_le_card
  intro i hi
  obtain ⟨h,k⟩ := mem_sdiff.mp hi
  obtain ⟨_,x,y⟩ := mem_filter.mp h
  exact mem_singleton.mpr (extra i (mem_compl.mp x) (mem_compl.mp y) k)

theorem almost (t : ℕ) : Almost (a t) (b t) (K t) (D t) := by
  refine certify (independent t) (path t) ?_ (.inl 2) ?_
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simp [a,b,K]
    rw [mem_singleton.mp hi]
    simp [a,b,K]
  rintro (i|p) _ out n
  · apply congrArg Sum.inl
    exact (show ∀ i : Fin 3, i ≠ 0 → i ≠ 1 → i = 2 by decide) i
      (fun e => n (mem_insert.mpr (.inl (congrArg Sum.inl e))))
      (fun e => n (mem_insert.mpr (.inr (mem_singleton.mpr (congrArg Sum.inl e)))))
  simp [b,K] at out

theorem side_size (t : ℕ) : (K t).card = t := by
  unfold K
  rw [card_image_of_injective _ (show Function.Injective (Sum.inr : Fin t → Vertex t)
    from fun _ _ h => Sum.inr.inj h),card_univ,Fintype.card_fin]

theorem counts (t : ℕ) :
    Fintype.card (Vertex t) = 3+t ∧ Fintype.card (Edge t) = 3+3*t := by
  simp [Vertex,Edge,Fintype.card_sum]

theorem busy_iff (t : ℕ) :
    2 * Fintype.card (Vertex t) ≤ Fintype.card (Edge t) ↔ 3 ≤ t := by
  rw [(counts t).1,(counts t).2]
  omega

/-- If i, j and k are xy, xz and yz, the complement of a proposed
independent set cannot contain all of x,y,z when that complement is a forest. -/
private theorem triangle {t : ℕ} {J : Finset (Vertex t)}
    (forest : Wood (a t) (b t) (internal (a t) (b t) Jᶜ))
    (i j k : Edge t) (ij : a t i = a t j) (ik : b t i = a t k)
    (jk : b t j = b t k)
    (x : a t i ∉ J) (y : b t i ∉ J) (z : b t j ∉ J) : False := by
  have di : i ≠ j := fun e => distinct t k
    ((ik.symm.trans (congrArg (b t) e)).trans jk)
  have dk : i ≠ k := fun e => distinct t i ((congrArg (a t) e).trans ik.symm)
  have dj : j ≠ k := fun e => distinct t i ((ij.trans (congrArg (a t) e)).trans ik.symm)
  let U : Finset (Vertex t) := {a t i,b t i,b t j}
  let I : Finset (Edge t) := {i,j,k}
  have inside : ∀ l ∈ I, a t l ∈ U ∧ b t l ∈ U := by
    intro l hl
    simp only [I,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> simp [U,ij,ik,jk]
  have subset : I ⊆ internal (a t) (b t) Jᶜ := by
    have dis : U ⊆ Jᶜ := by
      intro l hl
      simp only [U,mem_insert,mem_singleton] at hl
      apply mem_compl.mpr
      rcases hl with rfl|rfl|rfl
      · exact x
      · exact y
      exact z
    exact fun l hl => inner (dis (inside l hl).1) (dis (inside l hl).2)
  have cyc := forest U (by simp [U]) I subset inside
  have ei : I.card = 3 := by simp [I,di,dk,dj]
  have vu : U.card ≤ 3 := (card_insert_le _ _).trans (by
    have := card_insert_le (b t i) ({b t j} : Finset (Vertex t))
    rw [card_singleton] at this
    omega)
  omega

/-- All of these examples with a nonempty independent side require the
additional edge in the Almost certificate, regardless of the chosen side. -/
theorem no_forest (t : ℕ) (pos : 1 ≤ t) :
    ¬ ∃ J : Finset (Vertex t), (∀ i, a t i ∈ J → b t i ∉ J) ∧
      Wood (a t) (b t) (internal (a t) (b t) Jᶜ) := by
  rintro ⟨J,ind,forest⟩
  let u : Fin t := ⟨0,pos⟩
  by_cases x : Sum.inl 0 ∈ J
  · exact triangle forest (.inl 1) (.inr (1,u)) (.inr (2,u)) rfl rfl rfl
      (ind (.inl 2) x) (ind (.inl 0) x) (ind (.inr (0,u)) x)
  by_cases y : Sum.inl 1 ∈ J
  · exact triangle forest (.inl 0) (.inr (0,u)) (.inr (2,u)) rfl rfl rfl
      x (ind (.inl 1) y) (ind (.inr (1,u)) y)
  by_cases z : Sum.inl 2 ∈ J
  · exact triangle forest (.inl 2) (.inr (0,u)) (.inr (1,u)) rfl rfl rfl
      x y (ind (.inr (2,u)) z)
  exact triangle forest (.inl 2) (.inl 0) (.inl 1) rfl rfl rfl x y z

end Rainbow.Routes.Examples
