import Rainbow.Blueprint
import Rainbow.Shielded
/-! Two routing patterns for high degree rows and a crossing pattern. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {T U : Finset (V × V)} {z : V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}

variable {x y w r s v : V}

set_option maxHeartbeats 1500000 in
theorem outer_finish {z' x₁ x₂ y₁ y₂ w₁ w₂ t₁ t₂ : V}
    (sym : ∀ x y, c x y = c y x)
    (hx : Rich c 50 z x₁) (hy : Rich c 50 z x₂)
    (hw : Rich c 50 z w₁) (hv : Rich c 50 z w₂)
    (hx' : Rich c 50 z' x₁) (hy' : Rich c 50 z' x₂)
    (hw' : Rich c 50 z' w₁) (hv' : Rich c 50 z' w₂)
    (pts : [w₂,t₂,w₁,t₁,x₁,r,x₂,y₁,y₂,s,z,z'].Nodup)
    (cls : [c w₂ t₂,c x₁ t₂,c w₂ s,c w₁ t₁,c x₂ t₁,c w₁ s,
      c x₁ r,c x₂ r,c x₁ y₁,c y₁ w₁,c x₂ y₂,c y₂ w₂].Nodup) :
    Graph.Copy c univ Target := by
  refine pattern_copy z (c z z) sym pts cls Outer.check ?_ ?_
  · rintro ((i|i)|i) h t
    · rcases three i with h|h|h <;> subst i <;> cases t <;> first | rfl | exact sym w₁ y₁
    · rcases three i with h|h|h <;> subst i <;> cases t
      · rfl
      · rfl
      · rfl
      · rfl
      · exact sym w₂ y₂
      rfl
    contradiction
  rintro ((i|i)|⟨j,_|i⟩) h
  · contradiction
  · contradiction
  · cases j
    · exact hx
    exact hx'
  cases j
  · rcases three i with e|e|e <;> subst i
    · exact hy
    · exact hw
    exact hv
  rcases three i with e|e|e <;> subst i
  · exact hy'
  · exact hw'
  exact hv'

def Along {n : ℕ} (x y : Fin n) : Prop := x.val+1 = y.val ∨ y.val+1 = x.val
lemma along_sym {n : ℕ} (x y : Fin n) (h : Along x y) : Along y x := h.symm
lemma along_no {n : ℕ} (x : Fin n) : ¬ Along x x := by unfold Along;omega
lemma along_thin {n : ℕ} (S : Finset (Fin n)) (pos : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Along x y → Along x z → y = z := by
  obtain ⟨x,a,h⟩ := exists_max_image S Fin.val pos
  refine ⟨x,a,?_⟩
  intro y hy z hz e g
  have := h y hy
  have := h z hz
  unfold Along at *
  omega

lemma path_nodup {n : ℕ} {α : Type*} {f : Fin n → α} (inj : Function.Injective f)
    {l : List (Fin n)} (nd : l.Nodup) : (l.map f).Nodup := nd.map inj


variable {t : V}
set_option maxHeartbeats 2000000 in
theorem three_finish (f : Fin 5 → V)
    (sym : ∀ x y, c x y = c y x)
    (cr : ∀ i, Rich c 50 x (f i) ∧ Rich c 50 y (f i) ∧ Rich c 50 v (f i))
    (pts : [x,w,y,r,v,s,f 0,f 1,f 2,f 3,f 4].Nodup)
    (cls : [c x w,c y w,c x r,c v r,c (f 0) (f 1),c (f 2) (f 1),c (f 2) (f 3),
      c (f 4) (f 3),c s (f 4),c s (f 0)].Nodup) :
    Graph.Copy c univ Target := by
  refine pattern_copy x (c x w) sym pts cls Three.check ?_ ?_
  · rintro ((i|i)|⟨j,_|i⟩) h a
    · contradiction
    · rcases three i with e|e|e <;> subst i <;> cases a <;> first | rfl | exact sym _ _
    · cases j <;> cases a <;> rfl
    contradiction
  rintro ((i|i)|⟨j,_|i⟩) h
  · rcases three i with e|e|e <;> subst i
    · exact (cr 0).1
    · exact (cr 2).1
    exact (cr 4).1
  · contradiction
  · contradiction
  cases j
  · rcases three i with e|e|e <;> subst i
    · exact (cr 0).2.1
    · exact (cr 2).2.1
    exact (cr 4).2.1
  rcases three i with e|e|e <;> subst i
  · exact (cr 0).2.2
  · exact (cr 2).2.2
  exact (cr 4).2.2

set_option maxHeartbeats 3000000 in
theorem pair_finish (f : Fin 7 → V)
    (sym : ∀ x y, c x y = c y x)
    (cr : ∀ i, Rich c 50 x (f i) ∧ Rich c 50 y (f i))
    (pts : [x,w,y,s,t,f 0,f 1,f 2,f 3,f 4,f 5,f 6].Nodup)
    (cls : [c x w,c y w,c (f 0) (f 1),c (f 2) (f 1),c (f 2) (f 3),c (f 4) (f 3),
      c (f 4) (f 5),c (f 6) (f 5),c s (f 0),c s (f 4),c t (f 6),c t (f 2)].Nodup) :
    Graph.Copy c univ Target := by
  refine pattern_copy x (c x w) sym pts cls Pair.check ?_ ?_
  · rintro ((i|i)|⟨j,_|i⟩) h a
    · rcases three i with e|e|e <;> subst i <;> cases a <;> first | rfl | contradiction
    · rcases three i with e|e|e <;> subst i <;> cases a <;> first | rfl | contradiction
    · contradiction
    cases j <;> rcases three i with e|e|e <;> subst i <;> cases a <;>
      first | rfl | contradiction | exact sym _ _
  rintro ((i|i)|⟨j,_|i⟩) h
  · rcases three i with e|e|e <;> subst i
    · contradiction
    · exact (cr 2).1
    exact (cr 4).1
  · rcases three i with e|e|e <;> subst i
    · exact (cr 2).2
    · contradiction
    exact flip (cr 4).2
  · cases j
    · exact flip (cr 0).1
    exact flip (cr 6).1
  cases j
  · rcases three i with e|e|e <;> subst i
    · exact flip (cr 0).2
    · contradiction
    contradiction
  rcases three i with e|e|e <;> subst i
  · exact flip (cr 6).2
  · contradiction
  contradiction

end Rainbow.Diamond
