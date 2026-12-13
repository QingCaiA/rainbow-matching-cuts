import Rainbow.MatchForce
import Rainbow.SmallCores

/-! A single distribution works before host edges, vertices and colours are forbidden. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {W E V C : Type*} [Fintype W] [Fintype E] {a b : E → W}
    {c : V → V → C} {K J : Finset W} {D : Finset E} {S P : Finset V} {F B : Finset C}
    {q h s m A : ℕ}

open Filter

theorem matching_persistent (ne : ∀ i, a i ≠ b i) (cut : MatchingCut a b K D)
    (split : SplitWood a b) :
    Persistent a b := by
  intro j
  let u := Fintype.card W + Fintype.card E
  let h := 2*Fintype.card W + 5*Fintype.card E + j + 5
  let q := Fintype.card W + 3*Fintype.card E + j + j + 1
  let M := multiplier q u h
  let R := matchingToll q h K.card j + M^2 + 1
  have rp : 1 ≤ R := by unfold R; omega
  have mp : M^2 ≤ R := by unfold R; omega
  refine ⟨(16*R)^2,pow_pos (Nat.mul_pos (by decide) rp) _,?_⟩
  filter_upwards [deep_scale M (cutoff q u h) R rp mp,eventually_ge_atTop 1] with k hk pos
  obtain ⟨m,A,s,w,B,_,ws,bp,sq,wa,wb,size,cap,space,large,ex,hs,bd,fine,few,price⟩ := hk
  refine ⟨A,w,cap,wa,ws,any_budget pos w ws,?_⟩
  intro c hc P F hp hf Z sym loss
  have H : Caps c univ B m A :=
    ⟨hc.1,bp,sq,fun i => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  apply resilient_matching H ne cut split (by unfold h; omega : _ ≤ h)
    (by unfold q; omega : _ ≤ q) (by simpa using cap) (by simpa using size)
    (by simpa using space) hs bd fine (rfl : u = _) large few (by simpa using price)
    _ sym loss
  have e : matchingToll q h K.card P.card ≤ R := by
    have w' : matchingToll q h K.card P.card ≤ matchingToll q h K.card j := by unfold matchingToll; omega
    exact w'.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  rw [mass_sum]
  have z : ∑ i ∈ B, mass c univ {i} = 2 * ∑ i ∈ B, w i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => hc.2 i
  rw [z]
  exact (Nat.mul_le_mul_right _ e).trans_lt (ex.trans_le (by omega))

theorem cut_persistent (ne : ∀ i, a i ≠ b i) (split : SplitWood a b)
    (fit : Crown.Feasible a b) : Persistent a b := by
  obtain ⟨_,_,cut⟩ := cut_form.mp fit
  exact matching_persistent ne cut split

theorem small_iff (ne : ∀ i, a i ≠ b i) (split : SplitWood a b) :
    Crown.Below (Adj a b) ↔ ¬ Crown.Feasible a b :=
  ⟨fun small fit => (cut_persistent ne split fit).not_below small,
    fun no => (Crown.log_upper ne no).below⟩

theorem persistent_iff (ne : ∀ i, a i ≠ b i) (split : SplitWood a b) :
    Persistent a b ↔ Crown.Feasible a b := by
  refine ⟨fun pass => ?_,cut_persistent ne split⟩
  exact by_contra fun no => pass.not_below ((Crown.log_upper ne no).below)

theorem middle_iff (ne : ∀ i, a i ≠ b i) (split : SplitWood a b)
    {U : Finset W} (pos : U.Nonempty) (I : Finset E)
    (inside : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U) (busy : 2*U.card ≤ I.card) :
    Middle (Adj a b) ↔ Crown.Feasible a b := by
  refine ⟨?_,fun fit => (cut_persistent ne split fit).middle ne pos I inside busy⟩
  rintro ⟨L,lp,mid⟩
  by_contra no
  obtain ⟨k,⟨N,least,lower,_⟩,M,least',upper⟩ := (mid.and ((small_iff ne split).mpr no L)).exists
  have eq : N = M := least.unique least'
  subst M
  exact not_lt_of_ge ((div_lt_iff₀ (show 0 < (L : ℝ) by exact_mod_cast lp)).mp lower).le
    (by rwa [mul_comm] at upper)

end Rainbow.Routes
