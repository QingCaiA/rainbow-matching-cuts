import Rainbow.SplitFloor

open Finset
open scoped Classical
noncomputable section
namespace Rainbow.Stairs.Converse
open Routes
variable {W E : Type} [Fintype W] [Fintype E] {a b : E → W} {s : W → Bool}

noncomputable def active (a b : E → W) (s : W → Bool) (r : W → ℕ) (x : W) : Finset E :=
  univ.filter fun i => End a b i x ∧ s (a i)=s (b i) ∧ r (a i) ≤ r x ∧ r (b i) ≤ r x

omit [Fintype W] in
lemma peeling (low : ∀ t, ∀ U : Finset W, U.Nonempty → (∀ u ∈ U, s u=t) →
    ∃ u ∈ U, (incident a b U u).card ≤ limit t) (U : Finset W) :
    ∃ r : W → ℕ, Set.InjOn r ↑U ∧ (∀ x ∈ U, r x < U.card) ∧
      ∀ x ∈ U, ((active a b s r x).filter (fun i => a i ∈ U ∧ b i ∈ U)).card ≤ limit (s x) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => 0,by simp⟩
    obtain ⟨v,hv⟩ := ne
    let D := U.filter fun x => s x=s v
    obtain ⟨u,hu,hb⟩ := low (s v) D ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
      (fun _ h => (mem_filter.mp h).2)
    obtain ⟨um,side⟩ := mem_filter.mp hu
    obtain ⟨r,inj,bnd,cost⟩ := ih (U.erase u) (erase_ssubset um)
    let f := fun x => if x=u then (U.erase u).card else r x
    have atU : f u=(U.erase u).card := if_pos rfl
    have mem {x} (mx : x ∈ U) (nx : x≠u) := mem_erase.mpr ⟨nx,mx⟩
    have old {x} (nx : x≠u) : f x=r x := if_neg nx
    have small {x} (mx : x ∈ U) (nx : x≠u) : f x < f u := by
      rw [old nx,atU];exact bnd x (mem mx nx)
    refine ⟨f,?_,?_,?_⟩
    · intro x hx y hy e
      by_cases xu : x=u
      · by_contra bad
        subst x
        exact (small hy (Ne.symm bad)).ne e.symm
      by_cases yu : y=u
      · subst y;exact ((small hx xu).ne e).elim
      rw [old xu,old yu] at e
      exact inj (mem hx xu) (mem hy yu) e
    · intro x hx
      have l := card_lt_card (erase_ssubset um)
      by_cases m : x=u
      · rw [m,atU];exact l
      exact (small hx m).trans (atU.trans_lt l)
    intro x hx
    by_cases nx : x=u
    · subst x
      rw [side]
      refine le_trans (card_le_card ?_) hb
      intro i m
      obtain ⟨h,A,B⟩ := mem_filter.mp m
      obtain ⟨_,e,g,_⟩ := mem_filter.mp h
      have sa : s (a i)=s v := e.elim (fun q => (congrArg s q.symm).trans side)
        (fun q => g.trans ((congrArg s q.symm).trans side))
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨A,sa⟩,mem_filter.mpr ⟨B,g.symm.trans sa⟩,e⟩
    refine le_trans (card_le_card ?_) (cost x (mem hx nx))
    intro i m
    obtain ⟨h,A,B⟩ := mem_filter.mp m
    obtain ⟨_,e,g,p,q⟩ := mem_filter.mp h
    have au : a i≠u := fun z => not_le_of_gt (small hx nx) (z ▸ p)
    have bu : b i≠u := fun z => not_le_of_gt (small hx nx) (z ▸ q)
    rw [old au,old nx] at p
    rw [old bu,old nx] at q
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e,g,p,q⟩,mem A au,mem B bu⟩

lemma ranks (sp : Split a b) :
    ∃ (s : W → Bool) (r : W → ℕ), Function.Injective r ∧ (∀ x, r x < Fintype.card W) ∧
      ∀ x, (active a b s r x).card ≤ limit (s x) := by
  obtain ⟨s,l⟩ := sp
  obtain ⟨r,j,h,c⟩ := peeling l univ
  exact ⟨s,r,fun _ _ e => j (mem_univ _) (mem_univ _) e,
    fun x => by simpa only [card_univ] using h x (mem_univ _),
    fun x => by simpa using c x (mem_univ _)⟩

omit [Fintype W] in
lemma assign {r : W → ℕ} (cost : ∀ x, (active a b s r x).card ≤ limit (s x)) :
    ∃ F : W → E → Bool, (∀ x, Set.InjOn (F x) ↑(active a b s r x)) ∧
      ∀ x, s x=false → ∀ i, F x i=true := by
  have one (x : W) : ∃ f : E → Bool, Set.InjOn f ↑(active a b s r x) ∧
      (s x=false → ∀ i, f i=true) := by
    let T := active a b s r x
    by_cases m : s x=false
    · have h : T.card ≤ 1 := by simpa [limit,m,T] using cost x
      exact ⟨fun _ => true,fun _ u _ v _ => card_le_one.mp h _ u _ v,fun _ _ => rfl⟩
    obtain ⟨e⟩ : Nonempty (↥T ↪ Bool) := Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_coe,Fintype.card_bool];exact (cost x).trans (by unfold limit;split <;> decide))
    refine ⟨fun i => if h : i ∈ T then e ⟨i,h⟩ else false,?_,fun q => (m q).elim⟩
    intro i hi j hj eq
    simp only [dif_pos (show i ∈ T from hi),dif_pos (show j ∈ T from hj)] at eq
    exact congrArg Subtype.val (e.injective eq)
  choose f i t using one
  exact ⟨f,i,t⟩

end Rainbow.Stairs.Converse



