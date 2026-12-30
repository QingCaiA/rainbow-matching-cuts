import Rainbow.PairInsert
/-! Grow the two types of paths in the same induction. Only the first
projection must share the external rich rows. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes.Port
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {m A k d q h : ℕ}
    {T U : Finset (V × V)}

variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}
  {I P : Finset V} {K X : Finset W} {D J : Finset E} {F : Finset C}
  {f : W → V} {g : E → V}

lemma peel_cut (ne : ∀ i, a i ≠ b i) (cut : MatchingCut a b K D)
    (X : Finset W) (pos : X.Nonempty) :
    let J := internal a b Kᶜ
    ∃ v ∈ X, ∃ tag : E → Bool,
      Set.InjOn tag ↑(part a b J X \ part a b J (X.erase v)) := by
  intro J
  have wd : Crown.Wood a b (fun i => i ∈ D) :=
    fun L p U h => cut.forest L p U (fun _ e => (h _ e).1) (fun i e => (h i e).2)
  obtain ⟨v,hv,one⟩ := wd.peel ne X pos
  let Y := part a b J X \ part a b J (X.erase v)
  have inc (i) (hi : i ∈ Y) : End a b i v := by
    obtain ⟨j,out⟩ := mem_sdiff.mp hi
    obtain ⟨ij,ii⟩ := mem_inter.mp j
    obtain ⟨l,r⟩ := mem_internal.mp ii
    by_contra no
    exact out (mem_inter.mpr ⟨ij,mem_internal.mpr
      ⟨mem_erase.mpr ⟨fun h => no (.inl h.symm),l⟩,
       mem_erase.mpr ⟨fun h => no (.inr h.symm),r⟩⟩⟩)
  refine ⟨v,hv,fun i => decide (i ∈ D),?_⟩
  intro i hi j hj eq
  have iff' : i ∈ D ↔ j ∈ D := by simpa using eq
  obtain ⟨l,r⟩ := mem_inter.mp (mem_sdiff.mp hi).1
  obtain ⟨u,z⟩ := mem_inter.mp (mem_sdiff.mp hj).1
  by_cases h : i ∈ D
  · exact one i j ⟨h,mem_internal.mp r⟩ ⟨iff'.mp h,mem_internal.mp z⟩ (inc i hi) (inc j hj)
  exact cut.paired i (mem_sdiff.mpr ⟨l,h⟩) j (mem_sdiff.mpr ⟨u,mt iff'.mpr h⟩)
    v (inc i hi) (inc j hj)

lemma parents {v : W} {A : Finset E} {Z : Finset V}
    (ne : ∀ i, a i ≠ b i) (pos : Z.Nonempty)
    (tag : E → Bool) (mono : Set.InjOn tag ↑A)
    (old : ∀ i ∈ A, ∀ z, End a b i z → z ≠ v → f z ∈ Z)
    (inc : ∀ i ∈ A, End a b i v) :
    ∃ p : Bool → V, (∀ b, p b ∈ Z) ∧
      ∀ i ∈ A, ∀ z, End a b i z → z ≠ v → f z = p (tag i) := by
  have pick (t : Bool) : ∃ x ∈ Z, ∀ i ∈ A, tag i = t →
      ∀ z, End a b i z → z ≠ v → f z = x := by
    by_cases e : ∃ i ∈ A, tag i = t
    · obtain ⟨i,hi,rfl⟩ := e
      rcases inc i hi with l|l
      · refine ⟨f (b i),old _ hi _ (.inr rfl) (fun e => ne i (l.symm.trans e.symm)),?_⟩
        intro j hj same
        have a' := mono hj hi same
        subst j
        rintro z (rfl|rfl) h
        · exact (h l.symm).elim
        rfl
      refine ⟨f (a i),old _ hi _ (.inl rfl) (fun e => ne i (e.trans l)),?_⟩
      intro j hj same
      have a' := mono hj hi same
      subst j
      rintro z (rfl|rfl) h
      · rfl
      exact (h l.symm).elim
    obtain ⟨x,hx⟩ := pos
    exact ⟨x,hx,fun i hi eq => (e ⟨i,hi,eq⟩).elim⟩
  choose p spec using pick
  exact ⟨p,fun i => (spec i).1,fun i hi => (spec _).2 i hi rfl⟩

variable [Fintype C] (H : Field c S B m A k) (R : Pool c S B m k q (need h) d T I)
include H R

theorem plant (ne : ∀ i, a i ≠ b i) (cut : MatchingCut a b K D)
    (big : Fintype.card W + 2*Fintype.card E + I.card + F.card + 1 ≤ h)
    (X : Finset W) (j : ℕ) (size : j + X.card ≤ h) :
    ∃ f : W → V, ∃ g : E → V, (∀ x ∈ X, f x ∈ floorSet c T h d j) ∧
      Built c a b f g X (part a b (internal a b Kᶜ) X) (S \ I) F := by
  have hp : 1 ≤ h := by omega
  have deep := depth H R hp le_rfl
  let J := internal a b Kᶜ
  induction X using Finset.strongInductionOn generalizing j with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|pos
    · obtain ⟨r,hr⟩ := deep
      refine ⟨fun _ => r.1,fun _ => r.1,by simp,?_⟩
      have e : part a b (internal a b Kᶜ) ∅ = ∅ := by
        exact eq_empty_iff_forall_not_mem.mpr fun _ e =>
          not_mem_empty _ (mem_internal.mp (mem_inter.mp e).2).1
      rw [e]; constructor <;> simp
    obtain ⟨v,hv,tag,mono⟩ := peel_cut ne cut X pos
    let Y := X.erase v
    let L := part a b J Y
    let M := part a b J X
    have s : Y.card + 1 = X.card := card_erase_add_one hv
    obtain ⟨f,g,loc,built⟩ := ih Y (erase_ssubset hv) (j+1) (by omega)
    have row (i) (hi : i ∈ M) (z) (e : End a b i z) : z ∈ X :=
      side_end (mem_inter.mp hi).2 e
    have inc (i) (hi : i ∈ M \ L) : End a b i v := by
      obtain ⟨a',b'⟩ := mem_sdiff.mp hi
      by_contra no
      exact b' (mem_inter.mpr ⟨(mem_inter.mp a').1,mem_internal.mpr
        ⟨mem_erase.mpr ⟨fun h => no (.inl h.symm),row _ a' _ (.inl rfl)⟩,
         mem_erase.mpr ⟨fun h => no (.inr h.symm),row _ a' _ (.inr rfl)⟩⟩⟩)
    have live : (floorSet c T h d (j+1)).Nonempty :=
      (deep.mono (nested c T h d (by omega : j+1 ≤ h))).image _
    obtain ⟨p,live',other⟩ := parents (f := f) ne live tag mono
      (fun _ hi _ e u => loc _ (mem_erase.mpr ⟨u,row _ (mem_sdiff.mp hi).1 _ e⟩)) inc
    let Z := Y.image f ∪ L.image g
    let G := F ∪ inks c a b f g L
    have pc : (Z ∪ I).card ≤ h := by
      have r : Z.card ≤ Fintype.card W + Fintype.card E := (card_union_le ..).trans
        (Nat.add_le_add (card_image_le.trans (card_le_univ _)) (card_image_le.trans (card_le_univ _)))
      exact (card_union_le ..).trans (by omega)
    have fc : G.card ≤ h :=
      (card_union_le ..).trans ((Nat.add_le_add_left (inks_size ..) _).trans (by omega))
    obtain ⟨x,hx,w,good⟩ := sprout H R hp p live' (Z ∪ I) G pc fc
    have step : Step c (S \ I) Z G p x w :=
      ⟨fun e => good.root (mem_union_left _ e),fun i =>
        ⟨mem_sdiff.mpr ⟨(good.loc i).1,fun e => (good.loc i).2.1 (mem_union_right _ e)⟩,
          fun e => (good.loc i).2.1 (mem_union_left _ e),(good.loc i).2.2⟩,
        good.distinct,good.fresh,good.unique⟩
    have id : insert v Y = X := insert_erase hv
    obtain ⟨g',b'⟩ := extend_built (v := v) (not_mem_erase _ _) built
      (fun _ e _ a' => side_end (mem_inter.mp e).2 a')
      (fun _ u z e => id.symm ▸ row _ (mem_sdiff.mp u).1 z e) tag mono other step
    rw [id] at b'
    refine ⟨Function.update f v x,g',?_,b'⟩
    intro z hz
    by_cases e : z = v
    · rw [e,Function.update_self]; exact hx
    rw [Function.update_of_ne e]
    exact image_mono _ (nested c T h d (Nat.le_succ j)) (loc z (mem_erase.mpr ⟨e,hz⟩))

end Rainbow.Routes.Port
