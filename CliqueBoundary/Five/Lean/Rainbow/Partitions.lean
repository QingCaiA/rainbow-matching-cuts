import Rainbow.Projection
import Rainbow.Template

/-! Conditions on the multigraph before subdivision. -/
noncomputable section
namespace Rainbow.Crown
open Finset Routes
open scoped Classical
variable {W E : Type*}

def internalEdges (a b : E → W) (I : W → Prop) (M : E → Prop) (i : E) :=
  I (a i) ∧ I (b i) ∧ M i

structure Pattern (a b : E → W) (I : W → Prop) (M : E → Prop)
    (s : W → ℕ) (t : E → ℕ) (P : Finset ℕ) : Prop where
  poles : ∀ x, I x → s x ∈ P
  mids : ∀ i, M i → t i ∈ P
  inside : Wood a b (internalEdges a b I M)
  outside : Wood a b (fun i => ¬ I (a i) ∧ ¬ I (b i) ∧ ¬ M i)
  matchings : ∀ i j x, ¬ I x → M i → M j → End a b i x → End a b j x → t i = t j → i = j
  conflicts : ∀ i, ¬ M i → I (a i) → I (b i) → s (a i) ≠ s (b i)

def Fits (p : ℕ) (a b : E → W) : Prop :=
  ∃ I M s t, ∃ P : Finset ℕ, P.card ≤ p ∧ Pattern a b I M s t P

end Rainbow.Crown
