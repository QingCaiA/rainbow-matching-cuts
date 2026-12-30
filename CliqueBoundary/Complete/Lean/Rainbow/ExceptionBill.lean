import Rainbow.Exceptional
import Rainbow.ExceptionalSize
/-! Summing all degrees, including the small ones. The assumptions are
the absence of three explicit types of subdivided stars. -/
noncomputable section
open Finset
namespace Rainbow.Fans
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C]
  {c : V → V → C} {S T W Y : Finset V} {J : Finset C} {R : V → V → Prop}
  {q A s L r m : ℕ} {z : V}

def clipped (c : V → V → C) (S T : Finset V) (J : Finset C) (q m : ℕ) :=
  sel T (fun v => 2*(q+q*m) ≤ sizeAt c S J v)

set_option maxHeartbeats 1800000 in
theorem exception_bill (H : Window c S J m A) (sq : A ≤ s*s) (ceiling : s*s ≤ 4*A)
    (sp : 1 ≤ s) (ms : m ≤ s) (ts : T ⊆ S) (ys : Y ⊆ S) (thick : 4*(q+1+m) ≤ Y.card)
    (wp : 0 < W.card) (room : 2+2*r ≤ q)
    (dense : ∀ v ∈ T, W.card ≤ L*count W (R v))
    (internal : ∀ v ∈ T, ∀ U ⊆ W, (∀ j ∈ U, R v j) → W.card ≤ 2*L*U.card →
      Fails c v z T T R U r (4*L))
    (leaves : ∀ v ∈ T, ∀ P F U, ¬Arms c v z Y (nbr c S J v) (fun _ _ => True) ∅ r P F U)
    (heavy : Stops c S (clipped c S T J q m) W J R z r L) :
    (∑ v ∈ T, (nbr c S J v).card) ≤ 10000*L*(q+1)^2*A := by
  let X := clipped c S T J q m
  let M := (32*(q+1)^2*A)/(q+1+m)
  have pos : 0 < q+1+m := by omega
  have mx := Nat.div_mul_le_self (32*(q+1)^2*A) (q+1+m)
  have top (v) (hv : v ∈ T) : sizeAt c S J v ≤ M := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rcases max_degree H (ts hv) ys room thick (leaves v hv) with a|a
    · have j : 2*(q+q*m) ≤ 4*(q+1)*s := by
        linarith only [Nat.mul_le_mul_left q sp,Nat.mul_le_mul_left q ms,Nat.zero_le s]
      have k : q+1+m ≤ 2*(q+1)*s := by
        linarith only [Nat.mul_le_mul_left q sp,sp,ms,Nat.zero_le (q*s)]
      apply (Nat.mul_le_mul (a.trans j) k).trans
      linarith only [Nat.mul_le_mul_left (8*(q+1)^2) ceiling]
    have j : q+1+m ≤ Y.card := by omega
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ j).trans (a.trans (by
      linarith only [Nat.zero_le (q^2*A),Nat.zero_le (q*A),Nat.zero_le A]))
  have xt : X ⊆ T := fun _ h => (mem_sel.mp h).1
  have high := weighted_mass H (xt.trans ts) wp room (fun v h => dense v (xt h))
    (fun v h => (mem_sel.mp h).2) heavy (fun v h => top v (xt h))
  have size := size_bound H.sym H.top sq sp ts wp room dense internal
  have d : T.card ≤ 404*L*(q+1)*s := by
    linarith only [size,Nat.mul_le_mul_left (L*q) sp,Nat.zero_le (L*s)]
  have f : 2*(q+q*m) ≤ 4*(q+1)*s := by
    linarith only [Nat.mul_le_mul_left q sp,Nat.mul_le_mul_left q ms,Nat.zero_le s]
  have l : (∑ v ∈ T \ X, sizeAt c S J v) ≤ T.card*(2*(q+q*m)) :=
    (times (T \ X) _ (fun v h => le_of_not_ge fun e =>
      (mem_sdiff.mp h).2 (mem_sel.mpr ⟨(mem_sdiff.mp h).1,e⟩))).trans
      (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))
  have split : (∑ v ∈ T \ X, sizeAt c S J v) + (∑ v ∈ X, sizeAt c S J v) =
      ∑ v ∈ T, sizeAt c S J v := sum_sdiff xt
  change M*(q+1+m) ≤ _ at mx
  change (∑ v ∈ T, sizeAt c S J v) ≤ _
  linarith only [l,split,high,Nat.mul_le_mul d f,Nat.mul_le_mul_left (8*L) mx,
    Nat.mul_le_mul_left (1616*L*(q+1)^2) ceiling,Nat.zero_le (L*q^2*A),
    Nat.zero_le (L*q*A),Nat.zero_le (L*A)]

end Rainbow.Fans
