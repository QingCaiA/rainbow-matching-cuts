import Rainbow.CoreSplit

/-! A single feedback vertex for small remainders.
In the cone case the remainder can have any order. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open scoped Classical
variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}
  {T U L K : Finset W} {x y : W} {D : Finset E}

omit [Fintype W] [Fintype E] in
lemma handcount (ne : ∀ i, a i ≠ b i) (U : Finset W) (J : Finset E)
    (inside : ∀ i ∈ J, a i ∈ U ∧ b i ∈ U) :
    (∑ x ∈ U, (J.filter fun i => End a b i x).card) = J.card*2 := by
  have two (i : E) (hi : i ∈ J) : (U.filter (End a b i)).card = 2 := by
    have eq : U.filter (End a b i) = {a i,b i} := by
      ext x
      simp only [mem_filter,End,mem_insert,mem_singleton]
      exact ⟨fun p => p.2,fun p => ⟨by
        rcases p with rfl|rfl
        · exact (inside i hi).1
        exact (inside i hi).2,p⟩⟩
    simp [eq,ne i]
  have s := sum_congr (s₁ := J) (s₂ := J) rfl two
  simp only [card_filter,sum_const,smul_eq_mul] at s ⊢
  rw [sum_comm]
  exact s

theorem MatchingCut.edges (r : MatchingCut a b K D) (ne : ∀ i, a i ≠ b i)
    (sub : T ⊆ Kᶜ) (pos : T.Nonempty) : 2*(internal a b T).card ≤ 3*T.card-2 := by
  let I := internal a b T
  let M := I \ D
  have half : M.card*2 ≤ T.card := by
    rw [← handcount ne T M (fun _ h => mem_internal.mp (mem_sdiff.mp h).1)]
    apply le_trans _ (show ∑ _x ∈ T, (1:ℕ) ≤ T.card by simp)
    refine sum_le_sum fun x _ => card_le_one.mpr fun i hi j hj => ?_
    have ins : M ⊆ internal a b Kᶜ \ D := fun _ v =>
      mem_sdiff.mpr ⟨int_sub a b sub (mem_sdiff.mp v).1,(mem_sdiff.mp v).2⟩
    exact r.paired i (ins (mem_filter.mp hi).1) j (ins (mem_filter.mp hj).1) x
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have w := r.forest T pos (I ∩ D) inter_subset_right
    (fun _ v => mem_internal.mp (mem_inter.mp v).1)
  have h : I.card ≤ M.card + (I ∩ D).card := by
    apply le_trans _ (card_union_le ..)
    exact card_le_card fun i hi => mem_union.mpr (by
      by_cases e : i ∈ D
      · exact .inr (mem_inter.mpr ⟨hi,e⟩)
      exact .inl (mem_sdiff.mpr ⟨hi,e⟩))
  change 2*I.card ≤ _
  omega

omit [Fintype W] in
lemma heavy_size (ne : ∀ i, a i ≠ b i) (simple : Simple a b)
    (p : U.Nonempty) (high : ∀ x ∈ U, 2 ≤ (fan a b U x).card) :
    3 ≤ U.card ∧ U.card ≤ (internal a b U).card := by
  obtain ⟨x,hx⟩ := p
  have big : 3 ≤ U.card := by
    by_contra! e
    exact not_le_of_gt (high x hx) (low_two ne simple (by omega) hx)
  have sum := handcount ne U (internal a b U) (fun _ h => mem_internal.mp h)
  have lo : U.card*2 ≤ (internal a b U).card*2 := by
    rw [← sum]
    apply Book.below
    intro v hv
    refine (high v hv).trans (card_le_card ?_)
    intro i hi
    obtain ⟨l,g,t⟩ := fan_mem.mp hi
    exact mem_filter.mpr ⟨mem_internal.mpr ⟨l,g⟩,t⟩
  exact ⟨big,by omega⟩

omit [Fintype W] in
lemma outward (ne : ∀ i, a i ≠ b i) (simple : Simple a b)
    (two : (T \ U).card ≤ 2) (tx : x ∈ T \ U) (high : 2 ≤ (fan a b T x).card) :
    ∃ i ∈ fan a b T x, ∃ y ∈ U, End a b i y := by
  by_contra! no
  have sub : fan a b T x ⊆ fan a b (T \ U) x := by
    intro i hi
    obtain ⟨l,g,t⟩ := fan_mem.mp hi
    exact fan_mem.mpr ⟨mem_sdiff.mpr ⟨l,fun e => no i hi _ e (.inl rfl)⟩,
      mem_sdiff.mpr ⟨g,fun e => no i hi _ e (.inr rfl)⟩,t⟩
  exact not_le_of_gt high ((card_le_card sub).trans (low_two ne simple two tx))

omit [Fintype W] in
lemma more_fan {i : E} (u : U ⊆ T) (near : i ∈ fan a b T x)
    (far : x ∉ U) (edge : End a b i y) :
    (fan a b U y).card < (fan a b T y).card := by
  refine card_lt_card (ssubset_iff_of_subset (fan_sub a b y u) |>.mpr ?_)
  obtain ⟨l,g,h⟩ := fan_mem.mp near
  refine ⟨i,fan_mem.mpr ⟨l,g,edge⟩,fun e => far ?_⟩
  rcases h with rfl|rfl
  · exact (fan_mem.mp e).1
  exact (fan_mem.mp e).2.1

omit [Fintype W] in
private lemma degrees (ne : ∀ i, a i ≠ b i) (simple : Simple a b)
    (n : T.card ≤ 5) (p : T.Nonempty) (high : ∀ x ∈ T, 2 ≤ (fan a b T x).card)
    (cap : 2*(internal a b T).card ≤ 3*T.card-2) :
    ∃ x ∈ T, trees a b (T.erase x) := by
  obtain ⟨x,hx,maxi⟩ := exists_max_image T (fun x => (fan a b T x).card) p
  refine ⟨x,hx,?_⟩
  by_contra no
  obtain ⟨U,m,up,deg⟩ := dense_part ne no
  have u := m.trans (erase_subset ..)
  have count := card_sdiff_add_card_eq_card u
  have far : x ∉ U := fun h => (mem_erase.mp (m h)).1 rfl
  obtain ⟨large,lo⟩ := heavy_size ne simple up deg
  have few : (T \ U).card ≤ 2 := by omega
  obtain ⟨i,near,y,ty,e⟩ := outward ne simple few (mem_sdiff.mpr ⟨hx,far⟩) (high _ hx)
  have grow := more_fan u near far e
  have big : 3 ≤ (fan a b T x).card := (lt_of_le_of_lt (deg y ty) grow).trans_le (maxi _ (u ty))
  let M := internal a b U ∪ fan a b T x
  have dis : Disjoint (internal a b U) (fan a b T x) := disjoint_left.mpr fun _ l g =>
    far (side_end l (fan_mem.mp g).2.2)
  have sm : M ⊆ internal a b T := union_subset (int_sub a b u) fun _ h =>
    mem_internal.mpr ⟨(fan_mem.mp h).1,(fan_mem.mp h).2.1⟩
  have lim := card_le_card sm
  unfold M at lim
  rw [card_union_of_disjoint dis] at lim
  have sz : (T \ U).card = 2 := by omega
  obtain ⟨w,hw,wx⟩ := exists_mem_ne (show 1 < (T \ U).card by omega) x
  obtain ⟨j,jm,z,hz,edge⟩ := outward ne simple few hw (high w (mem_sdiff.mp hw).1)
  have outside : j ∉ M := by
    intro r
    rcases mem_union.mp r with l|g
    · exact (mem_sdiff.mp hw).2 (side_end l (fan_mem.mp jm).2.2)
    have xz : x ≠ z := fun h => far (h.symm ▸ hz)
    rcases (fan_mem.mp jm).2.2 with a'|a' <;> rcases (fan_mem.mp g).2.2 with b'|b' <;>
      rcases edge with c'|c' <;> first | exact wx (a'.trans b'.symm) | exact xz (b'.trans c'.symm) | exact (mem_sdiff.mp hw).2 ((a'.trans c'.symm).symm ▸ hz)
  have more := card_le_card (insert_subset (mem_internal.mpr
    ⟨(fan_mem.mp jm).1,(fan_mem.mp jm).2.1⟩) sm)
  rw [card_insert_of_not_mem outside] at more
  unfold M at more
  rw [card_union_of_disjoint dis] at more
  omega

theorem MatchingCut.feedback (r : MatchingCut a b K D)
    (ne : ∀ i, a i ≠ b i) (simple : Simple a b)
    (sub : T ⊆ Kᶜ) (n : T.card ≤ 5) (p : T.Nonempty) :
    ∃ x ∈ T, trees a b (T.erase x) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∀ x ∈ T, 2 ≤ (fan a b T x).card
    · exact degrees ne simple n p h (r.edges ne sub p)
    push_neg at h
    obtain ⟨v,hv,lo⟩ := h
    rcases (T.erase v).eq_empty_or_nonempty with e|k
    · exact ⟨v,hv,e.symm ▸ bare a b⟩
    obtain ⟨x,hx,small⟩ := ih _ (erase_ssubset hv) ((erase_subset ..).trans sub)
      ((card_le_card (erase_subset ..)).trans n) k
    refine ⟨x,(mem_erase.mp hx).2,trim_leaf (x := v) ne
      ((card_le_card (fan_sub a b v (erase_subset ..))).trans (by omega)) ?_⟩
    rwa [erase_right_comm]

end Rainbow.Routes
