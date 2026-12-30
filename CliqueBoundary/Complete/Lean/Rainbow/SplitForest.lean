import Rainbow.Grove
import Rainbow.Extend

noncomputable section
open Finset
namespace Rainbow.Routes
open scoped Classical
variable {W E V C : Type*} [Fintype W] [Fintype E] {a b : E → W}

noncomputable def internal (a b : E → W) (K : Finset W) :=
  univ.filter (fun i => a i ∈ K ∧ b i ∈ K)

/-- K is independent. Outside K, all but at most one edge form a forest. -/
structure Almost (a b : E → W) (K : Finset W) (D : Finset E) : Prop where
  indep : ∀ i, a i ∈ K → b i ∉ K
  inside : D ⊆ internal a b Kᶜ
  forest : Wood a b D
  extra : (internal a b Kᶜ \ D).card ≤ 1

end Rainbow.Routes
