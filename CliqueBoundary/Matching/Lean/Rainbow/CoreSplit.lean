import Rainbow.LeafSplit

/-! Several sufficient conditions for a partition into two induced forests. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open scoped Classical
variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}
  {T U L K : Finset W} {x y : W} {D : Finset E}

omit [Fintype W] in
lemma fans_disjoint (a b : E → W) (ne : ∀ i, a i ≠ b i) (x : W) (d : Disjoint L T) :
    Disjoint (fan a b (insert x L) x) (fan a b (insert x T) x) := by
  apply disjoint_left.mpr
  intro i hi hj
  have common (y) (u : y ∈ insert x L) (v : y ∈ insert x T) : y = x := by
    by_contra e
    exact disjoint_left.mp d ((mem_insert.mp u).resolve_left e) ((mem_insert.mp v).resolve_left e)
  obtain ⟨u,v,_⟩ := fan_mem.mp hi
  obtain ⟨w,z,_⟩ := fan_mem.mp hj
  exact ne i ((common _ u w).trans (common _ v z).symm)

omit [Fintype W] in
theorem divide_low (ne : ∀ i, a i ≠ b i)
    (thin : ∀ U ⊆ T, U.Nonempty → ∃ x ∈ U, (fan a b U x).card ≤ 3) :
    ∃ L R, Disjoint L R ∧ L ∪ R = T ∧ trees a b L ∧ trees a b R := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|p
    · exact ⟨∅,∅,by simp,by simp,bare a b,bare a b⟩
    obtain ⟨x,hx,small⟩ := thin T Subset.rfl p
    obtain ⟨L,R,d,eq,l,r⟩ := ih _ (erase_ssubset hx) (fun _ u => thin _ (u.trans (erase_subset ..)))
    have lu : L ⊆ T.erase x := eq ▸ subset_union_left
    have ru : R ⊆ T.erase x := eq ▸ subset_union_right
    have xl : x ∉ L := fun e => (mem_erase.mp (lu e)).1 rfl
    have xr : x ∉ R := fun e => (mem_erase.mp (ru e)).1 rfl
    have k : (fan a b (insert x L) x).card + (fan a b (insert x R) x).card ≤ 3 := by
      rw [← card_union_of_disjoint (fans_disjoint a b ne x d)]
      exact (card_le_card (union_subset (fan_sub _ _ _ (insert_subset hx (lu.trans (erase_subset ..))))
        (fan_sub _ _ _ (insert_subset hx (ru.trans (erase_subset ..)))))).trans small
    by_cases m : (fan a b (insert x L) x).card ≤ 1
    · exact ⟨insert x L,R,by simp [d,xr],by rw [insert_union,eq,insert_erase hx],
        trim_leaf ne m (by rwa [erase_insert xl]),r⟩
    exact ⟨L,insert x R,by simp [d,xl],by rw [union_insert,eq,insert_erase hx],
      l,trim_leaf (x := x) ne (by omega) (by rwa [erase_insert xr])⟩

theorem divide_all (ne : ∀ i, a i ≠ b i)
    (thin : ∀ U : Finset W, U.Nonempty → ∃ x ∈ U, (fan a b U x).card ≤ 3) :
    SplitWood a b := by
  obtain ⟨L,R,d,eq,l,r⟩ := divide_low (T := univ) ne (fun U _ => thin U)
  have h : Lᶜ = R := by
    ext x
    rw [mem_compl]
    have u : x ∈ L ∪ R := eq.symm ▸ mem_univ x
    exact ⟨fun e => (mem_union.mp u).resolve_left e,fun e f => disjoint_left.mp d f e⟩
  exact ⟨L,l,h.symm ▸ r⟩

theorem MatchingCut.light (r : MatchingCut a b K D) (ne : ∀ i, a i ≠ b i)
    (sub : T ⊆ Kᶜ) (pos : T.Nonempty) : ∃ x ∈ T, (fan a b T x).card ≤ 2 := by
  have wood : Crown.Wood a b (· ∈ D) := fun U hp J good =>
    r.forest U hp J (fun _ v => (good _ v).1) (fun _ v => (good _ v).2)
  have outside (i) (u : a i ∈ T) (v : b i ∈ T) (w : i ∉ D) :
      i ∈ internal a b Kᶜ \ D := mem_sdiff.mpr ⟨mem_internal.mpr ⟨sub u,sub v⟩,w⟩
  obtain ⟨x,m,h⟩ := Crown.local_degree (t := fun _ => 0) (P := {0}) ne pos wood
    (by simp) (fun y _ i j hi hj z w _ => r.paired i (outside _ hi.1 hi.2.1 z)
      j (outside _ hj.1 hj.2.1 w) y hi.2.2 hj.2.2)
  rw [card_singleton] at h
  exact ⟨x,m,h⟩

theorem MatchingCut.single (r : MatchingCut a b K D) (ne : ∀ i, a i ≠ b i)
    (simple : Simple a b) (one : K.card ≤ 1) : SplitWood a b := by
  apply divide_all ne
  intro U pos
  rcases (U \ K).eq_empty_or_nonempty with e|p
  · obtain ⟨x,h⟩ := pos
    have g := card_le_card_sdiff_add_card (s := U) (t := K)
    rw [e,card_empty] at g
    exact ⟨x,h,(low_two ne simple (by omega) h).trans (by decide)⟩
  obtain ⟨x,hx,z⟩ := r.light ne (fun _ v => mem_compl.mpr (mem_sdiff.mp v).2) p
  have k : U \ (U \ K) ⊆ K := by
    intro y hy
    obtain ⟨u,v⟩ := mem_sdiff.mp hy
    exact by_contra fun no => v (mem_sdiff.mpr ⟨u,no⟩)
  exact ⟨x,(mem_sdiff.mp hx).1,(fan_add simple sdiff_subset hx
    ((card_le_card k).trans one)).trans (by omega)⟩

omit [Fintype W] in
lemma star_wood (ne : ∀ i, a i ≠ b i) (simple : Simple a b)
    (x : W) (star : ∀ i ∈ internal a b T, End a b i x) : trees a b T := by
  by_contra no
  obtain ⟨U,u,p,high⟩ := dense_part ne no
  rcases (U.erase x).eq_empty_or_nonempty with e|⟨y,hy⟩
  · obtain ⟨z,hz⟩ := p
    have lo : U ⊆ {x} := fun w hw => mem_singleton.mpr (by_contra
      fun h => not_mem_empty w (e ▸ mem_erase.mpr ⟨h,hw⟩))
    have k := (card_le_card lo).trans (card_singleton x).le
    exact absurd (high z hz) (by have := low_two ne simple (by omega) hz; omega)
  have s : fan a b U y ⊆ fan a b {x,y} y := by
    intro i hi
    obtain ⟨l,g,t⟩ := fan_mem.mp hi
    have m := star i (mem_internal.mpr ⟨u l,u g⟩)
    refine fan_mem.mpr ⟨?_,?_,t⟩ <;> rcases m with rfl|rfl <;> rcases t with h|h <;>
      first | exact False.elim ((mem_erase.mp hy).1 h) | simp [h]
  have size : ({x,y} : Finset W).card ≤ 2 := (card_insert_le ..).trans (by simp)
  have lo := (card_le_card s).trans (low_two ne simple size (by simp))
  have := high y (mem_erase.mp hy).2
  omega

theorem MatchingCut.shift (r : MatchingCut a b K D) (ne : ∀ i, a i ≠ b i)
    (simple : Simple a b) (x : W) (side : trees a b (Kᶜ.erase x)) : SplitWood a b := by
  have eq : (insert x K)ᶜ = Kᶜ.erase x := by ext; simp
  refine ⟨insert x K,star_wood ne simple x ?_,eq.symm ▸ side⟩
  intro i h
  obtain ⟨l,g⟩ := mem_internal.mp h
  by_contra! e
  exact r.indep i ((mem_insert.mp l).resolve_left (fun j => e (.inl j.symm)))
    ((mem_insert.mp g).resolve_left (fun j => e (.inr j.symm)))

end Rainbow.Routes
