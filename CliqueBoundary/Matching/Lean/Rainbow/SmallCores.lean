import Rainbow.Five
import Rainbow.Examples
import Rainbow.OrdersExtra
import Rainbow.UpperTests

/-! Exact small-core boundary and a family beyond the bipartite theorem. -/
noncomputable section
open Finset Filter
namespace Rainbow.Routes
open scoped Classical
variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}

theorem Persistent.not_below (h : Persistent a b) : ¬ Crown.Below (Adj a b) := by
  intro small
  obtain ⟨L,pos,low⟩ := h.lower
  obtain ⟨k,hk,N,least,less⟩ := (low.and (small L)).exists
  have over := (div_lt_iff₀ (show 0 < (L : ℝ) by exact_mod_cast pos)).mp (hk N least.1)
  exact not_lt_of_ge over.le (by rwa [mul_comm] at less)

theorem persistent_small (ne : ∀ i, a i ≠ b i)
    (simple : ∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j)
    (small : Fintype.card W ≤ 5)
    (gap : Fintype.card W = 5 → ∃ x y : W, x ≠ y ∧ ∀ i,
      ¬ ((a i = x ∧ b i = y) ∨ (a i = y ∧ b i = x))) :
    Persistent a b := by
  obtain ⟨K,D,cut⟩ := through_five ne simple small gap
  exact simple_persistent ne cut simple

/-- The threshold falls strictly below the four-thirds scale precisely at K5.
No finite threshold assumption is made for the remaining graphs. -/
theorem five_iff (ne : ∀ i, a i ≠ b i)
    (simple : ∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j)
    (small : Fintype.card W ≤ 5) :
    Crown.Below (Adj a b) ↔ Fintype.card W = 5 ∧ Crown.Clique a b univ := by
  constructor
  · intro below
    by_contra bad
    apply (persistent_small ne simple small ?_).not_below below
    intro five
    by_contra! full
    apply bad
    refine ⟨five,fun x _ y _ xy => ?_⟩
    obtain ⟨i,h⟩ := full x y xy
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨i,.inl rfl,.inr rfl⟩
    exact ⟨i,.inr rfl,.inl rfl⟩
  rintro ⟨sz,cl⟩
  exact (Crown.five_upper ne cl (by rw [card_univ,sz])).below

theorem triangle_join_persistent (t : ℕ) : Persistent (Examples.a t) (Examples.b t) :=
  simple_persistent (Examples.distinct t) (Examples.almost t) (Examples.simple t)

theorem triangle_join_order (t : ℕ) (ht : 3 ≤ t) :
    Middle (Adj (Examples.a t) (Examples.b t)) := by
  apply (triangle_join_persistent t).middle (Examples.distinct t) (U := univ) _ univ
    (fun _ _ => ⟨mem_univ _,mem_univ _⟩)
  · simpa only [card_univ] using (Examples.busy_iff t).mpr ht
  exact ⟨.inl 0,mem_univ _⟩

end Rainbow.Routes
