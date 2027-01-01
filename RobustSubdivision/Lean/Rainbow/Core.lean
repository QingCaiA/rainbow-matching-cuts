import Rainbow.Subdivide
import Mathlib.Data.Fintype.Sum

/-! A test on the original multigraph. The edge set is indexed, including parallel edges. -/
noncomputable section
namespace Rainbow.Crown
open Finset Routes
open scoped Classical

variable {W E V C : Type*}

/-- The multigraph induced by the selected edges is a forest, by the edge count test. -/
def Wood (a b : E → W) (D : E → Prop) : Prop :=
  ∀ U : Finset W, U.Nonempty → ∀ J : Finset E,
    (∀ i ∈ J, D i ∧ a i ∈ U ∧ b i ∈ U) → J.card < U.card

/-- Independent vertices, a matching on the remainder, and a forest. -/
structure Cut (a b : E → W) (I : W → Prop) (M : E → Prop) : Prop where
  independent : ∀ i, I (a i) → I (b i) → False
  internal : ∀ i, M i → ¬ I (a i) ∧ ¬ I (b i)
  matching : ∀ i j x, M i → M j → End a b i x → End a b j x → i = j
  forest : Wood a b (fun i => ¬ I (a i) ∧ ¬ I (b i) ∧ ¬ M i)

def Feasible (a b : E → W) : Prop := ∃ I M, Cut a b I M

/-- Every nonempty subset has fewer internal edge colours than vertices. -/
def SparsePalette (c : V → V → C) (X : V → Prop) : Prop :=
  ∀ T : Finset V, T.Nonempty → (∀ x ∈ T, X x) →
    ∃ P : Finset C, P.card < T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y ∈ P

/-- Vertices in Y have identical off-diagonal columns at every third vertex. -/
def Twins (c : V → V → C) (Y : V → Prop) : Prop :=
  (∀ z x y, Y x → Y y → z ≠ x → z ≠ y → c z x = c z y) ∧
    SparsePalette c (fun x => ¬ Y x)

end Rainbow.Crown
