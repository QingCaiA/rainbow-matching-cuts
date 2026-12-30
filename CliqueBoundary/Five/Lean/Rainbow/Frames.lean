import Rainbow.Blueprint
import Rainbow.Shielded
/-! K₅ with a separate middle vertex on each edge. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Pent
open Routes Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {T U : Finset (V × V)} {z : V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}

variable {x y w r s v : V}

set_option maxHeartbeats 1500000 in
theorem outer_finish {x₁ x₂ y₁ y₂ w₁ w₂ t₁ t₂ : V}
    (sym : ∀ x y, c x y = c y x)
    (hx : Rich c 40 z x₁) (hy : Rich c 40 z x₂)
    (hw : Rich c 40 z w₁) (hv : Rich c 40 z w₂)
    (pts : [w₂,t₂,w₁,t₁,x₁,r,x₂,y₁,y₂,s,z].Nodup)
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
  rintro ((i|i)|(_|i)) h
  · contradiction
  · contradiction
  · exact hx
  rcases three i with e|e|e <;> subst i
  · exact hy
  · exact hw
  exact hv

set_option maxHeartbeats 1500000 in
theorem fork_finish {x₀ x₁ x₂ x₃ x₄ : V}
    (sym : ∀ x y, c x y = c y x)
    (hx : Rich c 40 x x₀ ∧ Rich c 40 x x₂ ∧ Rich c 40 x x₄)
    (hy : Rich c 40 y x₀ ∧ Rich c 40 y x₂ ∧ Rich c 40 y x₄)
    (pts : [x,w,y,x₀,x₁,x₂,x₃,x₄,s].Nodup)
    (cls : [c x w,c y w,c x₀ x₁,c x₂ x₁,c x₂ x₃,c x₄ x₃,c x₄ s,c x₀ s].Nodup) :
    Graph.Copy c univ Target := by
  refine pattern_copy x (c x w) sym pts cls Fork.check ?_ ?_
  · rintro ((i|i)|(_|i)) h t
    · contradiction
    · rcases three i with e|e|e <;> subst i <;> cases t <;> rfl
    · cases t <;> rfl
    contradiction
  rintro ((i|i)|(_|i)) h
  · rcases three i with e|e|e <;> subst i
    · exact hy.1
    · exact hy.2.1
    exact hy.2.2
  · contradiction
  · contradiction
  rcases three i with e|e|e <;> subst i
  · exact hx.1
  · exact hx.2.1
  exact hx.2.2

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

set_option maxHeartbeats 2000000 in
lemma chain_colors (f : Fin 5 → V) (F : Finset C)
    (sym : ∀ x y, c x y = c y x)
    (label : Function.Injective (fun i => c s (f i)))
    (clear : ∀ i, c s (f i) ∉ F)
    (free : ∀ i j, Along i j → c (f i) (f j) ∉ F)
    (skip : ∀ i j, Along i j → ∀ z, c (f i) (f j) ≠ c s (f z))
    (different : ∀ i j, Along i j → ∀ k l, Along k l → c (f i) (f j) = c (f k) (f l) →
      (i=k ∧ j=l) ∨ (i=l ∧ j=k))
    (eq : F = {c x w,c y w}) (diff : c x w ≠ c y w) :
    [c x w,c y w,c (f 0) (f 1),c (f 2) (f 1),c (f 2) (f 3),c (f 4) (f 3),
      c (f 4) s,c (f 0) s].Nodup := by
  subst F
  have a : Along (0 : Fin 5) 1 := .inl rfl
  have b : Along (2 : Fin 5) 1 := .inr rfl
  have d : Along (2 : Fin 5) 3 := .inl rfl
  have e : Along (4 : Fin 5) 3 := .inr rfl
  rw [sym (f 4) s,sym (f 0) s]
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,
    List.nodup_nil,and_true]
  have f₁ := free _ _ a
  have f₂ := free _ _ b
  have f₃ := free _ _ d
  have f₄ := free _ _ e
  have f₅ := clear 4
  have f₆ := clear 0
  simp only [mem_insert,mem_singleton,not_or] at f₁ f₂ f₃ f₄ f₅ f₆
  refine ⟨⟨diff,Ne.symm f₁.1,Ne.symm f₂.1,Ne.symm f₃.1,Ne.symm f₄.1,Ne.symm f₅.1,Ne.symm f₆.1⟩,
    ⟨Ne.symm f₁.2,Ne.symm f₂.2,Ne.symm f₃.2,Ne.symm f₄.2,Ne.symm f₅.2,Ne.symm f₆.2⟩,
    ⟨fun q => ?_,fun q => ?_,fun q => ?_,skip _ _ a _,skip _ _ a _⟩,
    ⟨fun q => ?_,fun q => ?_,skip _ _ b _,skip _ _ b _⟩,
    ⟨fun q => ?_,skip _ _ d _,skip _ _ d _⟩,⟨skip _ _ e _,skip _ _ e _⟩,
    fun q => (by decide : (4:Fin 5) ≠ 0) (label q)⟩
  · have := different _ _ a _ _ b q;omega
  · have := different _ _ a _ _ d q;omega
  · have := different _ _ a _ _ e q;omega
  · have := different _ _ b _ _ d q;omega
  · have := different _ _ b _ _ e q;omega
  have := different _ _ d _ _ e q;omega

end Rainbow.Pent
