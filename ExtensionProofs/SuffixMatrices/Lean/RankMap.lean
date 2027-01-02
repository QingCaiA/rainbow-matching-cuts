import Peeling
open Finset
open scoped Classical
noncomputable section
namespace Rainbow.Stairs.Converse
variable {V : Type}

noncomputable def before (S : Finset V) (r : V → ℕ) (x : V) := (S.filter fun y => r y<r x).card

lemma before_le (S : Finset V) (r : V → ℕ) (x : V) : before S r x ≤ S.card := card_filter_le ..

lemma before_mono (S : Finset V) {r : V → ℕ} {x y} (e : r x ≤ r y) :
    before S r x ≤ before S r y := by
  apply card_le_card
  intro z m
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,lt_of_lt_of_le (mem_filter.mp m).2 e⟩

lemma before_lt {S : Finset V} {r : V → ℕ} {x y} (u : x ∈ S) (e : r x < r y) :
    before S r x < before S r y := by
  apply card_lt_card
  refine ⟨?_,fun bad => (lt_irrefl (r x)) (mem_filter.mp (bad (mem_filter.mpr ⟨u,e⟩))).2⟩
  intro z m
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,lt_trans (mem_filter.mp m).2 e⟩

lemma enumerate (S : Finset V) (r : V → ℕ) (inj : Function.Injective r) :
    ∃ d : Fin S.card → V, (∀ i, d i ∈ S ∧ before S r (d i) = i.val) ∧
      ∀ x ∈ S, ∃ i, d i=x := by
  have le (x) (hx : x ∈ S) : before S r x<S.card := by
    apply card_lt_card
    exact ⟨filter_subset ..,fun b => (lt_irrefl (r x)) (mem_filter.mp (b hx)).2⟩
  let f := fun x : ↥S => (⟨before S r x.val,le _ x.property⟩ : Fin S.card)
  have j : Function.Injective f := by
    intro x y e
    have t : before S r x.val=before S r y.val := congrArg Fin.val e
    rcases lt_trichotomy (r x.val) (r y.val) with h|h|h
    · exact ((before_lt x.property h).ne t).elim
    · exact Subtype.ext (inj h)
    exact ((before_lt y.property h).ne t.symm).elim
  let eq := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨j,by simp⟩)
  refine ⟨fun i => (eq.symm i).val,fun i => ⟨(eq.symm i).property,?_⟩,?_⟩
  · exact congrArg Fin.val (eq.apply_symm_apply i)
  intro x h
  exact ⟨eq ⟨x,h⟩,congrArg Subtype.val (eq.symm_apply_apply ⟨x,h⟩)⟩

variable [Fintype V]

lemma refineRanks (t : V → ℕ) : ∃ r : V → ℕ, Function.Injective r ∧
    ∀ x y, t x<t y → r x<r y := by
  let j := Fintype.equivFin V
  let n := Fintype.card V
  let r := fun x => t x*n+(j x).val
  have mono (x y) (lt : t x<t y) : r x<r y := by
    have p := Nat.mul_le_mul_right n lt
    change (t x+1)*n ≤ t y*n at p
    rw [Nat.succ_mul] at p
    have : (j x).val<n := (j x).isLt
    unfold r
    omega
  refine ⟨r,?_,mono⟩
  intro x y eq
  rcases lt_trichotomy (t x) (t y) with l|l|l
  · exact ((mono _ _ l).ne eq).elim
  · unfold r at eq
    rw [l] at eq
    exact j.injective (Fin.ext (Nat.add_left_cancel eq))
  exact ((mono _ _ l).ne eq.symm).elim

noncomputable def flag (p q : Bool) := if p then q else true

/-- The order construction is a literal Stairs.matrix on exactly |V| vertices.
A pair is paid by the vertex of larger priority, with one mark or two. -/
theorem encode (s : V → Bool) (t : V → ℕ) :
    ∃ (x y k : ℕ) (a : Fin x → Fin k) (d : Fin x → ℕ) (p : Fin x → Fin k) (b : Fin y → Fin k)
      (f : V → Board x y) (ink : V × Bool → Fin k),
      x+y=Fintype.card V ∧ Monotone d ∧ (∀ i,d i≤y) ∧ Function.Injective f ∧
      Function.Injective ink ∧ ∀ u v, t v<t u →
        matrix a d p b (f u) (f v)=ink (u,flag (s u) (s v)) := by
  obtain ⟨r,inj,mono⟩ := refineRanks t
  let X := univ.filter fun z => s z=true
  let Y := univ.filter fun z => ¬s z=true
  obtain ⟨l,hl,ll⟩ := enumerate X r inj
  obtain ⟨h,hh,rr⟩ := enumerate Y r inj
  have one (u : V) : ∃ z : Board X.card Y.card,
      (∃ i, z=Sum.inl i ∧ l i=u ∧ s u=true) ∨ (∃ j, z=Sum.inr j ∧ h j=u ∧ s u=false) := by
    by_cases a : s u=true
    · obtain ⟨i,m⟩ := ll u (mem_filter.mpr ⟨mem_univ _,a⟩)
      exact ⟨_,.inl ⟨i,rfl,m,a⟩⟩
    obtain ⟨j,m⟩ := rr u (mem_filter.mpr ⟨mem_univ _,a⟩)
    exact ⟨_,.inr ⟨j,rfl,m,Bool.eq_false_iff.mpr a⟩⟩
  choose f hf using one
  have back (u) : Sum.elim l h (f u)=u := by
    rcases hf u with ⟨i,a,b,_⟩|⟨i,a,b,_⟩ <;> rw [a] <;> exact b
  let ink := Fintype.equivFin (V × Bool)
  let d := fun i => before Y r (l i)
  have cut : Monotone d := by
    intro i j e
    apply before_mono
    by_contra! a
    have u := before_lt (hl j).1 a
    rw [(hl j).2,(hl i).2] at u
    exact (not_lt_of_ge (Fin.le_def.mp e)) u
  refine ⟨X.card,Y.card,_,fun i => ink (l i,false),d,fun i => ink (l i,true),
    fun j => ink (h j,true),f,ink,?_,cut,fun _ => before_le ..,?_,ink.injective,?_⟩
  · simpa only [card_univ] using filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset V))
      (fun z => s z=true)
  · exact fun _ _ e => (back _).symm.trans ((congrArg (Sum.elim l h) e).trans (back _))
  intro u v q
  have lt := mono _ _ q
  rcases hf u with ⟨i,fi,rfl,si⟩|⟨i,fi,rfl,si⟩ <;>
    rcases hf v with ⟨j,fj,rfl,sj⟩|⟨j,fj,rfl,sj⟩
  · have le := before_lt (hl j).1 lt
    rw [(hl i).2,(hl j).2] at le
    simp [fi,fj,si,sj,matrix,flag,max_eq_left (Fin.le_def.mpr le.le)]
  · have le := before_lt (hh j).1 lt
    rw [(hh j).2] at le
    simp [fi,fj,si,sj,matrix,cell,flag,d,le]
  · have le := before_mono Y lt.le
    rw [(hh i).2] at le
    simp [fi,fj,si,sj,matrix,cell,flag,d,not_lt.mpr le]
  have le := before_lt (hh j).1 lt
  rw [(hh i).2,(hh j).2] at le
  simp [fi,fj,si,sj,matrix,flag,max_eq_left (Fin.le_def.mpr le.le)]
end Rainbow.Stairs.Converse

