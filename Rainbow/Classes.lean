import Rainbow.Feedback

/-! Complete cut tests on cones and on simple cores through order seven. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open scoped Classical
variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W} {K : Finset W}
  {D : Finset E} {x : W}

def UniversalPoint (a b : E → W) (x : W) :=
  ∀ y, x ≠ y → ∃ i, End a b i x ∧ End a b i y

omit [Fintype W] in
lemma point_degree (u : UniversalPoint a b x) {T : Finset W} (tx : x ∈ T) :
    T.card ≤ (fan a b T x).card + 1 := by
  let other (i : E) := if x = a i then b i else a i
  have sub : T.erase x ⊆ (fan a b T x).image other := by
    intro y hy
    obtain ⟨e,hy⟩ := mem_erase.mp hy
    obtain ⟨i,l,g⟩ := u y e.symm
    refine mem_image.mpr ⟨i,fan_mem.mpr (Crown.edge_inside tx hy e.symm l g),?_⟩
    unfold other
    split
    next h => exact (g.resolve_left (fun z => e (z.trans h.symm))).symm
    next h => exact (g.resolve_right (fun z => e (z.trans (l.resolve_left h).symm))).symm
  have le := (card_le_card sub).trans card_image_le
  have := card_erase_add_one tx
  omega

theorem MatchingCut.cone (r : MatchingCut a b K D) (ne : ∀ i, a i ≠ b i)
    (simple : Simple a b) (u : UniversalPoint a b x) : SplitWood a b := by
  by_cases k : x ∈ K
  · apply r.single ne simple
    apply le_trans _ (card_singleton x).le
    apply card_le_card
    intro y hy
    apply mem_singleton.mpr
    by_contra e
    obtain ⟨i,l,g⟩ := u _ (Ne.symm e)
    rcases l with rfl|rfl <;> rcases g with rfl|rfl <;>
      first | exact e rfl | exact r.indep i k hy | exact r.indep i hy k
  apply r.shift ne simple x
  by_contra fail
  obtain ⟨U,m,p,h⟩ := dense_part ne fail
  have out : x ∉ U := fun v => (mem_erase.mp (m v)).1 rfl
  have sz := (heavy_size ne simple p h).1
  let T := insert x U
  have sub : T ⊆ Kᶜ := insert_subset (mem_compl.mpr k) (m.trans (erase_subset ..))
  obtain ⟨y,ty,low⟩ := r.light ne sub ⟨x,mem_insert_self ..⟩
  rcases mem_insert.mp ty with rfl|hy
  · have e := point_degree u (mem_insert_self y U)
    rw [card_insert_of_not_mem out] at e
    unfold T at low
    omega
  obtain ⟨i,l,g⟩ := u y (fun e => out (e.symm ▸ hy))
  have near : i ∈ fan a b T x := fan_mem.mpr
    (Crown.edge_inside (mem_insert_self ..) (mem_insert_of_mem hy)
      (fun e => out (e.symm ▸ hy)) l g)
  exact not_lt_of_ge low ((h y hy).trans_lt (more_fan (subset_insert ..) near out g))

theorem MatchingCut.seven (r : MatchingCut a b K D) (ne : ∀ i, a i ≠ b i)
    (simple : Simple a b) (n : Fintype.card W ≤ 7) : SplitWood a b := by
  by_cases l : K.card ≤ 1
  · exact r.single ne simple l
  have size : Kᶜ.card ≤ 5 := by rw [card_compl]; omega
  rcases Kᶜ.eq_empty_or_nonempty with e|p
  · refine ⟨K,?_,e.symm ▸ bare a b⟩
    have no : internal a b K = ∅ := eq_empty_of_forall_not_mem fun i hi =>
      r.indep i (mem_internal.mp hi).1 (mem_internal.mp hi).2
    intro U pos J j _
    rw [no] at j
    have := card_le_card j
    rw [card_empty] at this
    exact this.trans_lt (card_pos.mpr pos)
  obtain ⟨x,_,h⟩ := r.feedback ne simple Subset.rfl size p
  exact r.shift ne simple x h

def Classified (a b : E → W) :=
  (Persistent a b ↔ Crown.Feasible a b) ∧
  (Crown.Below (Adj a b) ↔ ¬ Crown.Feasible a b) ∧
  (∀ U : Finset W, U.Nonempty → ∀ I : Finset E, (∀ i ∈ I, a i ∈ U ∧ b i ∈ U) →
    2*U.card ≤ I.card → (Middle (Adj a b) ↔ Crown.Feasible a b))

theorem classify (ne : ∀ i, a i ≠ b i)
    (shift : Crown.Feasible a b → SplitWood a b) : Classified a b := by
  by_cases fit : Crown.Feasible a b
  · have d := shift fit
    exact ⟨persistent_iff ne d,small_iff ne d,fun _ p i => middle_iff ne d p i⟩
  have small := (Crown.log_upper ne fit).below
  refine ⟨⟨fun h => (h.not_below small).elim,fun u => (fit u).elim⟩,
    ⟨fun _ => fit,fun _ => small⟩,fun _ _ _ _ _ => ⟨?_,fun u => (fit u).elim⟩⟩
  rintro ⟨L,lp,mid⟩
  obtain ⟨k,⟨N,least,lower,_⟩,M,least',upper⟩ := (mid.and (small L)).exists
  have eq : N = M := least.unique least'
  subst M
  exact (not_lt_of_ge ((div_lt_iff₀ (show 0 < (L : ℝ) by exact_mod_cast lp)).mp lower).le
    (by rwa [mul_comm] at upper)).elim

theorem cone_classification (ne : ∀ i, a i ≠ b i) (simple : Simple a b)
    (u : UniversalPoint a b x) : Classified a b := by
  apply classify ne
  intro fit
  obtain ⟨_,_,r⟩ := cut_form.mp fit
  exact r.cone ne simple u

theorem seven_classification (ne : ∀ i, a i ≠ b i) (simple : Simple a b)
    (n : Fintype.card W ≤ 7) : Classified a b := by
  apply classify ne
  intro fit
  obtain ⟨_,_,r⟩ := cut_form.mp fit
  exact r.seven ne simple n

theorem first_gap_bound (ne : ∀ i, a i ≠ b i) (simple : Simple a b)
    (fit : Crown.Feasible a b) (more : ¬ ∃ K D, Almost a b K D) :
    6 ≤ Fintype.card W := by
  by_contra! h
  apply more
  apply through_five ne simple (by omega)
  intro five
  by_contra! full
  have cl : Crown.Clique a b univ := by
    intro x _ y _ xy
    obtain ⟨i,p⟩ := full x y xy
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨i,.inl rfl,.inr rfl⟩
    exact ⟨i,.inr rfl,.inl rfl⟩
  have := fit.bound ne cl
  rw [card_univ] at this
  omega

end Rainbow.Routes
