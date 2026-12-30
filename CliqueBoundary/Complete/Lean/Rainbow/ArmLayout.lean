import Rainbow.GrowStar
import Rainbow.FanTarget
import Rainbow.Join
/-! Realize the recursively selected star on the indexed edges of the fan. -/
noncomputable section
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Fans
open Book Routes
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {T X P U U₀ : Finset V} {F : Finset C}
    {r : ℕ} {v z : V} {R : V → V → Prop}

structure Layout (c : V → V → C) (v z : V) (R : V → V → Prop)
    (P : Finset V) (F : Finset C) (U : Finset V) (f g : Fin r → V) : Prop where
  live : ∀ i, f i ∈ P ∧ g i ∈ P ∧ f i ≠ v ∧ f i ≠ z ∧ g i ≠ v ∧ g i ≠ z
  see : ∀ i, ∀ u ∈ U, R (f i) u
  leafi : Function.Injective f
  midi : Function.Injective g
  apart : ∀ i j, g i ≠ f j
  paint : ∀ i, c v (g i) ∈ F ∧ c (f i) (g i) ∈ F
  fir : Function.Injective (fun i => c v (g i))
  sec : Function.Injective (fun i => c (f i) (g i))
  split : ∀ i j, c v (g i) ≠ c (f j) (g j)

lemma cons_mono {α : Type*} {f : Fin r → α} {x : α} (inj : Function.Injective f)
    (avoid : ∀ i, f i ≠ x) : Function.Injective (Fin.cons x f : Fin (r+1) → α) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp at *
  · exact (avoid _ h.symm).elim
  · exact (avoid _ h).elim
  exact inj h

lemma layout (st : Arms c v z T X R U₀ r P F U) :
    v ∈ P ∧ z ∈ P ∧ ∃ f g : Fin r → V, (∀ i, f i ∈ T) ∧ Layout c v z R P F U f g := by
  induction st with
  | start =>
    refine ⟨by simp,by simp,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),?_⟩
    constructor <;> intro i <;> exact Fin.elim0 i
  | @step j y P F U i prev row col leaf mid ne one two dif ih =>
    obtain ⟨vp,zp,f,g,t,h⟩ := ih
    have f1 (t) := (h.live t).1
    have g1 (t) := (h.live t).2.1
    have c1 (t) := (h.paint t).1
    have c2 (t) := (h.paint t).2
    let f' : Fin (i+1) → V := Fin.cons y f
    let g' : Fin (i+1) → V := Fin.cons j g
    refine ⟨by simp [vp],by simp [zp],f',g',?_,?_⟩
    · intro l
      cases l using Fin.cases with
      | zero => exact row
      | succ j => exact t j
    constructor
    · intro l
      cases l using Fin.cases with
      | zero =>
        simp only [f',g',Fin.cons_zero]
        exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),
          fun e => leaf (e.symm ▸ vp),fun e => leaf (e.symm ▸ zp),
          fun e => mid (e.symm ▸ vp),fun e => mid (e.symm ▸ zp)⟩
      | succ l =>
        simp only [f',g',Fin.cons_succ]
        exact ⟨mem_insert_of_mem (mem_insert_of_mem (f1 l)),
          mem_insert_of_mem (mem_insert_of_mem (g1 l)),(h.live l).2.2⟩
    · intro l u hu
      cases l using Fin.cases with
      | zero => exact (mem_sel.mp hu).2
      | succ t => exact h.see t u (mem_sel.mp hu).1
    · exact cons_mono h.leafi fun t e => leaf (e ▸ f1 t)
    · exact cons_mono h.midi fun t e => mid (e ▸ g1 t)
    · intro u w
      cases u using Fin.cases <;> cases w using Fin.cases <;> simp only [f',g',Fin.cons_zero,Fin.cons_succ]
      · exact ne
      · exact fun e => mid (e.symm ▸ f1 _)
      · exact fun e => leaf (e ▸ g1 _)
      exact h.apart _ _
    · intro u
      cases u using Fin.cases with
      | zero => simp [f',g']
      | succ u => simp [f',g',c1 u,c2 u]
    · have eq : (fun t => c v (g' t)) = (Fin.cons (c v j) (fun t => c v (g t)) :
          Fin (i+1) → C) := by funext t;cases t using Fin.cases <;> simp [g']
      rw [eq]
      exact cons_mono h.fir fun t e => one (e ▸ c1 t)
    · have eq : (fun t => c (f' t) (g' t)) = (Fin.cons (c y j) (fun t => c (f t) (g t)) :
          Fin (i+1) → C) := by funext t;cases t using Fin.cases <;> simp [g',f']
      rw [eq]
      exact cons_mono h.sec fun t e => two (e ▸ c2 t)
    intro u w
    cases u using Fin.cases <;> cases w using Fin.cases <;> simp only [f',g',Fin.cons_zero,Fin.cons_succ]
    · exact dif
    · exact fun e => one (e.symm ▸ c2 _)
    · exact fun e => two (e ▸ c1 _)
    exact h.split _ _

noncomputable def hub (r : ℕ) : Finset (W r) := insert (.inl 0) (univ.image Sum.inr)
noncomputable def radial (r : ℕ) (i : Fin r) : E r := .inr (0,i)
noncomputable def poles (v : V) (f : Fin r → V) : W r → V := Sum.elim (fun _ => v) f
noncomputable def mids (v : V) (g : Fin r → V) : E r → V := Sum.elim (fun _ => v) (fun p => g p.2)

lemma on_hub {x : W r} (h : x ∈ hub r) :
    x = .inl 0 ∨ ∃ i, x = .inr i := by
  rcases mem_insert.mp h with h|h
  · exact .inl h
  obtain ⟨i,_,e⟩ := mem_image.mp h
  exact .inr ⟨i,e.symm⟩

lemma spoke {e : E r} (h : e ∈ internal (a r) (b r) (hub r)) :
    ∃ i, e = radial r i := by
  obtain ⟨a',b'⟩ := mem_internal.mp h
  cases e with
  | inl u =>
    simp [a,b,hub] at a' b'
    exact (ne_of_lt u.property (a'.trans b'.symm)).elim
  | inr p =>
    simp [a,hub] at a'
    exact ⟨p.2,congrArg Sum.inr (Prod.ext a' rfl)⟩

lemma place_star {f g : Fin r → V} (h : Layout c v z R P F U f g) :
    Set.InjOn (poles v f) ↑(hub r) ∧
    Routes.Placed c (a r) (b r) (poles v f) (mids v g) (internal (a r) (b r) (hub r)) ∧
    inks c (a r) (b r) (poles v f) (mids v g) (internal (a r) (b r) (hub r)) ⊆ F := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy e
    rcases on_hub hx with rfl|⟨i,rfl⟩ <;> rcases on_hub hy with rfl|⟨j,rfl⟩
    · rfl
    · exact ((h.live j).2.2.1 e.symm).elim
    · exact ((h.live i).2.2.1 e).elim
    exact congrArg Sum.inr (h.leafi e)
  · constructor
    · intro i hi x
      obtain ⟨t,rfl⟩ := spoke hi
      cases x with
      | inl _ => exact (h.live t).2.2.2.2.1
      | inr j => exact h.apart t j
    · intro i hi j hj e
      obtain ⟨u,rfl⟩ := spoke hi
      obtain ⟨w,rfl⟩ := spoke hj
      exact congrArg (radial r) (h.midi e)
    intro i hi j hj x y hx hy e
    obtain ⟨u,rfl⟩ := spoke hi
    obtain ⟨w,rfl⟩ := spoke hj
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · obtain rfl : u=w := h.fir e; exact ⟨rfl,rfl⟩
    · exact (h.split u w e).elim
    · exact (h.split w u e.symm).elim
    obtain rfl : u=w := h.sec e; exact ⟨rfl,rfl⟩
  intro i hi
  rcases mem_union.mp hi with h'|h' <;> obtain ⟨j,hj,rfl⟩ := mem_image.mp h' <;>
    obtain ⟨u,rfl⟩ := spoke hj
  · exact (h.paint u).1
  exact (h.paint u).2

end Rainbow.Fans
