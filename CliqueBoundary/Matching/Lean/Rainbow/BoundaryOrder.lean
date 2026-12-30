import Rainbow.AllCuts

/-! User-facing quantifiers. The lower bound exhibits one realizable
sequence. The upper bound works for every later order and every sequence. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes.Port
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {m A k d q h : ℕ}
    {T U : Finset (V × V)}

open Filter
variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}
  {I P : Finset V} {K X : Finset W} {D J : Finset E} {F : Finset C}
  {f : W → V} {g : E → V}

theorem one_vector (ne : ∀ i, a i ≠ b i) (fit : Crown.Feasible a b) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊(k : ℝ) ^ ((4 : ℝ)/3) / L⌋₊
      ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c univ (Adj a b) := by
  obtain ⟨L,lp,h⟩ := persist ne fit 0
  refine ⟨L,lp,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨_,w,_,_,s,e,all⟩ := hk
  refine ⟨w,s,e,?_⟩
  intro c hc
  obtain ⟨f,g,inj,ok,_⟩ := all c hc ∅ ∅ (by simp) (by simp)
    (fun _ _ => False) (fun _ _ => Iff.rfl) (by simp [volume,count,sel])
  exact realize_copy hc.1 inj ok

theorem all_vectors (ne : ∀ i, a i ≠ b i)
    {U : Finset W} (pos : U.Nonempty) (I : Finset E)
    (inside : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U) (busy : 2*U.card ≤ I.card)
    {k n : ℕ} (kp : 1 ≤ k) (large : 12288*(k : ℝ)^((4 : ℝ)/3) ≤ n)
    (w : Fin k → ℕ) (sum : (∑ i, w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬ Graph.Copy c univ (Adj a b) := by
  obtain ⟨c,h,fence⟩ := universal_fence kp large sum
  refine ⟨c,h,?_⟩
  intro cp
  have sl := routing fence cp (subdivided_paths ne)
  let f : W → W ⊕ E := Sum.inl
  have bd := capacity sl (fun i eq => ne i (Sum.inl.inj eq)) (pos.image f) I
    (fun i hi => ⟨mem_image_of_mem f (inside i hi).1,mem_image_of_mem f (inside i hi).2⟩)
  rw [card_image_of_injective _ (show Function.Injective f from fun _ _ e => Sum.inl.inj e)] at bd
  omega

theorem eight_vectors :
    (∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊(k : ℝ)^((4 : ℝ)/3) / L⌋₊
      ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c →
          Graph.Copy c univ (Adj Eight.a Eight.b)) ∧
    (∀ k n : ℕ, 1 ≤ k → 12288*(k : ℝ)^((4 : ℝ)/3) ≤ n →
      ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
        ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
          ¬ Graph.Copy c univ (Adj Eight.a Eight.b)) := by
  obtain ⟨cv,ce,_,fit,_⟩ := boundary_eight
  exact ⟨one_vector Eight.ne fit,fun _ _ =>
    all_vectors Eight.ne (univ_nonempty : (univ : Finset Eight.V).Nonempty) univ
      (fun _ _ => ⟨mem_univ _,mem_univ _⟩) (by simp [cv,ce])⟩

end Rainbow.Routes.Port
