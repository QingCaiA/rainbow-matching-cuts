import Rainbow.Core

/-! Removing a vertex of degree at most one gives ranks on a multigraph forest.
All edge indices are retained, including those on the same pair of vertices. -/
noncomputable section
namespace Rainbow.Crown
open Finset Routes
open scoped Classical

variable {W E : Type*} {a b : E → W} {D : E → Prop}

def Within (a b : E → W) (D : E → Prop) (U : Finset W) (i : E) :=
  D i ∧ a i ∈ U ∧ b i ∈ U

theorem Wood.peel [Fintype E] (forest : Wood a b D) (ne : ∀ i, a i ≠ b i)
    (U : Finset W) (hu : U.Nonempty) :
    ∃ x ∈ U, ∀ i j, Within a b D U i → Within a b D U j →
      End a b i x → End a b j x → i = j := by
  let J := univ.filter (Within a b D U)
  let G := fun x => J.filter (fun i => End a b i x)
  have inside (i : E) (hi : i ∈ J) : Within a b D U i := (mem_filter.mp hi).2
  have one (i : E) (hi : i ∈ J) :
      (U.filter (End a b i)).card = 2 := by
    have h : U.filter (End a b i) = {a i, b i} := by
      ext y
      simp only [mem_filter,End,mem_insert,mem_singleton]
      exact ⟨fun e => e.2,fun e => ⟨by
        rcases e with rfl|rfl
        · exact (inside i hi).2.1
        exact (inside i hi).2.2,e⟩⟩
    simp [h,ne i]
  have total : (∑ x ∈ U, (G x).card) = J.card * 2 := by
    simp only [G,card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ J, (2 : ℕ) := by
        apply sum_congr rfl
        intro i hi
        simpa only [card_filter] using one i hi
      _ = _ := by simp
  have small : J.card < U.card := forest U hu J inside
  have low : ∃ x ∈ U, (G x).card ≤ 1 := by
    by_contra! all
    have h := sum_le_sum (s := U) (f := fun _ => 2) (g := fun x => (G x).card)
      (fun x hx => all x hx)
    rw [sum_const,smul_eq_mul,total] at h
    omega
  obtain ⟨x,hx,h⟩ := low
  have inc (i : E) (hi : Within a b D U i) (e : End a b i x) : i ∈ G x :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,e⟩
  exact ⟨x,hx,fun i j u v e f => card_le_one.mp h i (inc i u e) j (inc j v f)⟩

end Rainbow.Crown
