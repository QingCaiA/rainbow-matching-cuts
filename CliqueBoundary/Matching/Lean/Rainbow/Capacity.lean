import Rainbow.Partitions

/-! Local degree and clique tests on multigraphs. -/
noncomputable section
namespace Rainbow.Crown
open Finset Routes
open scoped Classical

variable {W E : Type*} {a b : E → W} {I : W → Prop} {M : E → Prop}
  {s : W → ℕ} {t : E → ℕ} {P : Finset ℕ} {U : Finset W} {p : ℕ}

def Clique (a b : E → W) (U : Finset W) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ i, End a b i x ∧ End a b i y

theorem Clique.sub {T : Finset W} (h : Clique a b U) (sub : T ⊆ U) : Clique a b T :=
  fun x hx y hy => h x (sub hx) y (sub hy)

def Incident (a b : E → W) (U : Finset W) (x : W) (i : E) :=
  a i ∈ U ∧ b i ∈ U ∧ End a b i x

theorem edge_inside {x y : W} {i : E} (hx : x ∈ U) (hy : y ∈ U) (e : x ≠ y)
    (u : End a b i x) (v : End a b i y) : Incident a b U x i := by
  refine ⟨?_,?_,u⟩ <;>
    rcases u with rfl|rfl <;> rcases v with h|h <;> subst y <;> first | assumption | contradiction

private lemma pieces {V : Type*} (s : Finset V) (q : V → Prop) :
    s.card ≤ (s.filter q).card + (s.filter fun x => ¬ q x).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  by_cases u : q x <;> simp [hx,u]

variable [Fintype E]

def degree (a b : E → W) (U : Finset W) (x : W) :=
  (univ.filter (Incident a b U x)).card

theorem Clique.lower (cl : Clique a b U) (x : W) (hx : x ∈ U) :
    U.card ≤ degree a b U x + 1 := by
  let other (i : E) := if x = a i then b i else a i
  have sub : U.erase x ⊆ (univ.filter (Incident a b U x)).image other := by
    intro y hy
    obtain ⟨e,hy⟩ := mem_erase.mp hy
    obtain ⟨i,u,v⟩ := cl _ hx _ hy e.symm
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,edge_inside hx hy e.symm u v⟩,?_⟩
    unfold other
    split
    next h => exact (v.resolve_left (fun z => e (z.trans h.symm))).symm
    next h => exact (v.resolve_right (fun z => e (z.trans (u.resolve_left h).symm))).symm
  have le : (U.erase x).card ≤ degree a b U x := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem hx] at le
  omega

/-- A forest plus a proper edge colouring by P has a low-degree vertex
in every nonempty induced subgraph. Multiplicity counts toward degree. -/
theorem local_degree (ne : ∀ i, a i ≠ b i) (hu : U.Nonempty)
    {D : E → Prop} (wood : Wood a b D)
    (lab : ∀ i, a i ∈ U → b i ∈ U → ¬ D i → t i ∈ P)
    (proper : ∀ x ∈ U, ∀ i j, Incident a b U x i → Incident a b U x j →
      ¬ D i → ¬ D j → t i = t j → i = j) :
    ∃ x ∈ U, degree a b U x ≤ P.card + 1 := by
  obtain ⟨x,hx,leaf⟩ := wood.peel ne U hu
  let J := univ.filter (Incident a b U x)
  have h (i : E) (hi : i ∈ J) : Incident a b U x i := (mem_filter.mp hi).2
  have one : (J.filter D).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ei,di⟩ := mem_filter.mp hi
    obtain ⟨ej,dj⟩ := mem_filter.mp hj
    exact leaf i j ⟨di,(h i ei).1,(h i ei).2.1⟩ ⟨dj,(h j ej).1,(h j ej).2.1⟩
      (h i ei).2.2 (h j ej).2.2
  have cost : (J.filter fun i => ¬ D i).card ≤ P.card := by
    apply card_le_card_of_injOn t
    · intro i hi
      obtain ⟨u,v⟩ := mem_filter.mp hi
      exact lab _ (h i u).1 (h i u).2.1 v
    intro i hi j hj
    obtain ⟨u,v⟩ := mem_filter.mp hi
    obtain ⟨w,z⟩ := mem_filter.mp hj
    exact proper x hx i j (h i u) (h j w) v z
  refine ⟨x,hx,?_⟩
  change J.card ≤ _
  have := pieces J D
  omega

theorem Pattern.light (h : Pattern a b I M s t P) (ne : ∀ i, a i ≠ b i)
    (hu : U.Nonempty) (out : ∀ x ∈ U, ¬ I x) :
    ∃ x ∈ U, degree a b U x ≤ P.card + 1 := by
  have isM (i : E) (u : a i ∈ U) (v : b i ∈ U)
      (k : ¬ (¬ I (a i) ∧ ¬ I (b i) ∧ ¬ M i)) : M i :=
    Classical.byContradiction fun m => k ⟨out _ u,out _ v,m⟩
  apply local_degree (t := t) ne hu h.outside
  · exact fun i u v k => h.mids _ (isM i u v k)
  exact fun x hx i j u v l r => h.matchings i j x (out _ hx)
    (isM i u.1 u.2.1 l) (isM j v.1 v.2.1 r) u.2.2 v.2.2

theorem Pattern.fibre (h : Pattern a b I M s t P) (ne : ∀ i, a i ≠ b i)
    (cl : Clique a b U) (inside : ∀ x ∈ U, I x) (j : ℕ) :
    (U.filter fun x => s x = j).card ≤ 2 := by
  let T := U.filter fun x => s x = j
  rcases T.eq_empty_or_nonempty with e|ht
  · change T.card ≤ _
    simp [e]
  have full (i) (u : a i ∈ T) (v : b i ∈ T) : internalEdges a b I M i := by
    obtain ⟨l,k⟩ := mem_filter.mp u
    obtain ⟨r,z⟩ := mem_filter.mp v
    exact ⟨inside _ l,inside _ r,Classical.byContradiction fun m =>
      h.conflicts i m (inside _ l) (inside _ r) (k.trans z.symm)⟩
  obtain ⟨x,hx,d⟩ := local_degree (P := ∅) (t := t) ne ht h.inside
    (fun i u v k => (k (full i u v)).elim) (fun _ _ i _ u _ k => (k (full i u.1 u.2.1)).elim)
  have tcl : Clique a b T := cl.sub (filter_subset _ _)
  simpa using (tcl.lower x hx).trans (Nat.add_le_add_right d 1)

theorem Pattern.inside_bound (h : Pattern a b I M s t P) (ne : ∀ i, a i ≠ b i)
    (cl : Clique a b U) (inside : ∀ x ∈ U, I x) : U.card ≤ P.card*2 := by
  have sub : U ⊆ P.biUnion (fun j => U.filter fun x => s x = j) :=
    fun x hx => mem_biUnion.mpr ⟨s x,h.poles x (inside x hx),mem_filter.mpr ⟨hx,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ (fun j _ => h.fibre ne cl inside j))

theorem Pattern.outside_bound (h : Pattern a b I M s t P) (ne : ∀ i, a i ≠ b i)
    (cl : Clique a b U) (out : ∀ x ∈ U, ¬ I x) : U.card ≤ P.card+2 := by
  rcases U.eq_empty_or_nonempty with rfl|hu
  · simp
  obtain ⟨x,hx,d⟩ := h.light ne hu out
  exact (cl.lower x hx).trans (Nat.add_le_add_right d 1)

theorem Fits.bound (fit : Fits p a b) (ne : ∀ i, a i ≠ b i)
    (cl : Clique a b U) : U.card ≤ 3*p+2 := by
  obtain ⟨I,M,s,t,P,budget,h⟩ := fit
  have l := h.inside_bound ne (cl.sub (filter_subset I U)) (fun _ hx => (mem_filter.mp hx).2)
  have r := h.outside_bound ne (cl.sub (filter_subset (fun x => ¬ I x) U))
    (fun _ hx => (mem_filter.mp hx).2)
  have := pieces U I
  omega

omit [Fintype E] in
theorem Cut.pattern (h : Cut a b I M) :
    Pattern a b I M (fun _ => 0) (fun _ => 0) {0} := by
  refine ⟨fun _ _ => by simp,fun _ _ => by simp,?_,h.forest,
    fun i j x _ u v l r _ => h.matching i j x u v l r,
    fun i _ u v => (h.independent i u v).elim⟩
  intro T ht J f
  have empty : J = ∅ := eq_empty_iff_forall_not_mem.mpr fun i hi =>
    h.independent i (f i hi).1.1 (f i hi).1.2.1
  simpa [empty] using card_pos.mpr ht

theorem Feasible.bound (fit : Feasible a b) (ne : ∀ i, a i ≠ b i)
    (cl : Clique a b U) : U.card ≤ 4 := by
  obtain ⟨I,M,h⟩ := fit
  have small : (U.filter I).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra e
    obtain ⟨i,u,v⟩ := cl x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 e
    have u' := (mem_filter.mp hx).2
    have v' := (mem_filter.mp hy).2
    rcases u with rfl|rfl <;> rcases v with k|k <;> subst y <;>
      first | contradiction | exact h.independent i u' v' | exact h.independent i v' u'
  have r := h.pattern.outside_bound ne (cl.sub (filter_subset (fun x => ¬ I x) U))
    (fun _ hx => (mem_filter.mp hx).2)
  rw [card_singleton] at r
  have := pieces U I
  omega

end Rainbow.Crown
