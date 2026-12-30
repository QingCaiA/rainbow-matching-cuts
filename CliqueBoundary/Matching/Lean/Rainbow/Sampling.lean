import Rainbow.Reservoir
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset

/-! Deterministic common-neighbour selection with a family of forbidden subsets. -/
noncomputable section
namespace Rainbow.Routes
open Finset Book
open scoped Classical
variable {X Y : Type*} {U : Finset X} {T : Finset Y} {E : X → Y → Prop}
  {r a m t p d : ℕ} {B : Finset (Finset X)}

/-- The penalty m is an upper bound on the original number of candidates.
Keep it fixed as the candidate set shrinks. -/
theorem sample_avoid
    (small : U.card ≤ m) (deg : ∀ x ∈ U, a ≤ count T (E x))
    (bad : ∀ I ∈ B, count T (fun y => ∀ x ∈ I, E x y) ≤ t)
    (test : T.card^d*r + m*(t^d*B.card) < a^d*U.card) :
    ∃ L ⊆ U, r < L.card ∧ ∀ I ∈ B, ¬ I ⊆ L := by
  induction d generalizing U B with
  | zero =>
    simp only [pow_zero,one_mul] at test
    refine ⟨U,Subset.rfl,by omega,fun I h _ => ?_⟩
    have z := Nat.le_mul_of_pos_right m (card_pos.mpr ⟨I,h⟩)
    omega
  | succ d ih =>
    let F (y : Y) := sel U (fun x => E x y)
    let G (y : Y) := sel B (fun I => ∀ x ∈ I, E x y)
    have high : a*U.card ≤ ∑ y ∈ T, (F y).card := by
      rw [mul_comm]
      exact (below U _ deg).trans_eq (swap_count U T E)
    have low : (∑ y ∈ T, (G y).card) ≤ t*B.card := by
      rw [mul_comm,← swap_count B T (fun I y => ∀ x ∈ I, E x y)]
      exact times B t bad
    have pick : ∃ y ∈ T, T.card^d*r + m*(t^d*(G y).card) < a^d*(F y).card := by
      by_contra! fail
      have u := sum_le_sum fail
      rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum] at u
      rw [pow_succ,pow_succ,pow_succ] at test
      linarith only [u,test,Nat.mul_le_mul_left (a^d) high,
        Nat.mul_le_mul_left (m*t^d) low]
    obtain ⟨y,_,hy⟩ := pick
    have sub : F y ⊆ U := filter_subset ..
    obtain ⟨L,sl,cl,free⟩ := ih ((card_le_card sub).trans small)
      (fun x hx => deg x (sub hx)) (fun I hI => bad I (mem_sel.mp hI).1) hy
    exact ⟨L,sl.trans sub,cl,fun I hI inc =>
      free I (mem_sel.mpr ⟨hI,fun x hx => (mem_sel.mp (sl (inc hx))).2⟩) inc⟩

/-- Every p-subset of the output, chosen after sampling, has a large pool. -/
theorem sample_pool (deg : ∀ x ∈ U, a ≤ count T (E x))
    (test : T.card^d*r + U.card*(t^d*U.card^p) < a^d*U.card) :
    ∃ L ⊆ U, r < L.card ∧ ∀ I ⊆ L, I.card = p →
      t < count T (fun y => ∀ x ∈ I, E x y) := by
  let B := sel (U.powersetCard p) (fun I => count T (fun y => ∀ x ∈ I, E x y) ≤ t)
  have bd : B.card ≤ U.card^p :=
    (card_le_card (show B ⊆ U.powersetCard p from fun _ h => (mem_sel.mp h).1)).trans
      ((card_powersetCard ..).le.trans (Nat.choose_le_pow ..))
  obtain ⟨L,sub,cl,ok⟩ := sample_avoid le_rfl deg
    (fun I (h : I ∈ B) => (mem_sel.mp h).2)
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ bd)) _) test)
  refine ⟨L,sub,cl,fun I si ci => ?_⟩
  exact lt_of_not_ge fun k =>
    ok I (mem_sel.mpr ⟨mem_powersetCard.mpr ⟨si.trans sub,ci⟩,k⟩) si

end Rainbow.Routes
