import Rainbow.MatchOrders

/-! Internal incidence counts, leaf insertion and a two-forest partition. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open scoped Classical

variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}
  {T U L K : Finset W} {x y : W}

def Simple (a b : E → W) :=
  ∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j

noncomputable def fan (a b : E → W) (T : Finset W) (x : W) :=
  univ.filter (Crown.Incident a b T x)

abbrev trees (a b : E → W) (T : Finset W) := Wood a b (internal a b T)

omit [Fintype W] in
lemma fan_mem {i : E} : i ∈ fan a b T x ↔ a i ∈ T ∧ b i ∈ T ∧ End a b i x := by
  simp [fan,Crown.Incident]

omit [Fintype W] in
lemma int_sub (a b : E → W) (sub : U ⊆ T) : internal a b U ⊆ internal a b T :=
  fun _ e => mem_internal.mpr ⟨sub (mem_internal.mp e).1,sub (mem_internal.mp e).2⟩

omit [Fintype W] in
lemma fan_sub (a b : E → W) (x : W) (sub : U ⊆ T) : fan a b U x ⊆ fan a b T x :=
  fun _ e => fan_mem.mpr ⟨sub (fan_mem.mp e).1,sub (fan_mem.mp e).2.1,(fan_mem.mp e).2.2⟩

omit [Fintype W] in
lemma fan_add (simple : Simple a b)
    (u : U ⊆ T) (tx : x ∈ U) (v : (T \ U).card ≤ 1) :
    (fan a b T x).card ≤ (fan a b U x).card + 1 := by
  let f (i : E) := if x = a i then b i else a i
  have ends (i) (hi : i ∈ fan a b T x) :
      (a i = x ∧ b i = f i) ∨ (b i = x ∧ a i = f i) := by
    by_cases e : x = a i
    · exact .inl ⟨e.symm,(if_pos e).symm⟩
    exact .inr ⟨((fan_mem.mp hi).2.2.resolve_left e).symm,(if_neg e).symm⟩
  have inj : Set.InjOn f ↑(fan a b T x) := by
    intro i hi j hj eq
    apply simple
    rcases ends i hi with ⟨l,r⟩|⟨l,r⟩ <;>
      rcases ends j hj with ⟨p,q⟩|⟨p,q⟩ <;> simp only [l,r,p,q,eq] <;> simp
  have low : (fan a b T x \ fan a b U x).card ≤ 1 := by
    apply le_trans _ v
    refine card_le_card_of_injOn f ?_ (inj.mono (by exact sdiff_subset))
    intro i hi
    obtain ⟨st,no⟩ := mem_sdiff.mp hi
    obtain ⟨m,n,l⟩ := fan_mem.mp st
    rcases ends i st with ⟨p,q⟩|⟨p,q⟩
    · exact mem_sdiff.mpr ⟨q ▸ n,fun h => no (fan_mem.mpr ⟨p.symm ▸ tx,q.symm ▸ h,l⟩)⟩
    exact mem_sdiff.mpr ⟨q ▸ m,fun h => no (fan_mem.mpr ⟨q.symm ▸ h,p.symm ▸ tx,l⟩)⟩
  have := card_sdiff_add_card_eq_card (fan_sub a b x u)
  omega

omit [Fintype W] in
lemma singleton_fan (ne : ∀ i, a i ≠ b i) (x) : fan a b {x} x = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro i h
  exact ne i ((mem_singleton.mp (fan_mem.mp h).1).trans (mem_singleton.mp (fan_mem.mp h).2.1).symm)

omit [Fintype W] in
theorem low_two (ne : ∀ i, a i ≠ b i) (simple : Simple a b)
    (small : T.card ≤ 2) (tx : x ∈ T) : (fan a b T x).card ≤ 1 := by
  have u := singleton_subset_iff.mpr tx
  have v : (T \ {x}).card ≤ 1 := by have g := card_sdiff_add_card_eq_card u; rw [card_singleton] at g; omega
  simpa [singleton_fan ne x] using fan_add simple u (mem_singleton_self x) v

omit [Fintype W] in
lemma trim_leaf (ne : ∀ i, a i ≠ b i) (thin : (fan a b T x).card ≤ 1) (tail : trees a b (T.erase x)) :
    trees a b T := by
  intro V hv J sub hit
  by_cases h : x ∈ V
  · rcases (V.erase x).eq_empty_or_nonempty with e|p
    · have only (z) (hz : z ∈ V) : z = x := by
        by_contra neq
        exact not_mem_empty z (e ▸ mem_erase.mpr ⟨neq,hz⟩)
      have empty : J = ∅ := by
        -- In this case a loop is the only possible obstruction.
        apply eq_empty_of_forall_not_mem
        intro i hi
        have z := hit i hi
        exact ne i ((only _ z.1).trans (only _ z.2).symm)
      simpa [empty] using card_pos.mpr hv
    have rest : ∀ i ∈ J \ fan a b T x, a i ≠ x ∧ b i ≠ x := by
      intro i hi
      obtain ⟨hj,m⟩ := mem_sdiff.mp hi
      obtain ⟨u,v⟩ := mem_internal.mp (sub hj)
      exact ⟨fun e => m (fan_mem.mpr ⟨u,v,.inl e.symm⟩),fun e => m (fan_mem.mpr ⟨u,v,.inr e.symm⟩)⟩
    have cut : ∀ i ∈ J \ fan a b T x, ∀ L : Finset W, a i ∈ L ∧ b i ∈ L →
        a i ∈ L.erase x ∧ b i ∈ L.erase x := fun i hi _ t =>
      ⟨mem_erase.mpr ⟨(rest i hi).1,t.1⟩,mem_erase.mpr ⟨(rest i hi).2,t.2⟩⟩
    have k := tail _ p (J \ fan a b T x) (fun i e =>
      mem_internal.mpr (cut i e _ (mem_internal.mp (sub (mem_sdiff.mp e).1))))
      (fun i e => cut i e _ (hit i (mem_sdiff.mp e).1))
    have := card_le_card_sdiff_add_card (s := J) (t := fan a b T x)
    have := card_erase_add_one h
    omega
  exact tail _ hv _ (fun i hi => mem_internal.mpr
    ⟨mem_erase.mpr ⟨fun e => h (e ▸ (hit i hi).1),(mem_internal.mp (sub hi)).1⟩,
      mem_erase.mpr ⟨fun e => h (e ▸ (hit i hi).2),(mem_internal.mp (sub hi)).2⟩⟩) hit

omit [Fintype W] in
lemma bare (a b : E → W) : trees a b ∅ := by
  intro V hv J sub _
  have e : J = ∅ := eq_empty_of_forall_not_mem fun _ h => not_mem_empty _ (mem_internal.mp (sub h)).1
  simpa [e] using card_pos.mpr hv

omit [Fintype W] in
theorem dense_part (ne : ∀ i, a i ≠ b i) (fail : ¬ trees a b T) :
    ∃ U ⊆ T, U.Nonempty ∧ ∀ x ∈ U, 2 ≤ (fan a b U x).card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|p
    · exact (fail (e ▸ bare a b)).elim
    by_cases f : ∃ x ∈ T, (fan a b T x).card ≤ 1
    · obtain ⟨x,tx,one⟩ := f
      obtain ⟨U,u,d⟩ := ih _ (erase_ssubset tx) (fun e => fail (trim_leaf ne one e))
      exact ⟨U,u.trans (erase_subset ..),d⟩
    push_neg at f
    exact ⟨T,Subset.rfl,p,fun x e => f x e⟩

end Rainbow.Routes
