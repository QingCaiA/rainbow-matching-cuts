import Rainbow.Laws
namespace Rainbow.Transfer942
open Finset Filter ChainRate Damage
variable {X : Type*} [Fintype X] {G : X → X → Prop}

def Bounds (G : X → X → Prop) :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, Interpolate.Least G k N ∧
    rate k / L < N ∧ (N:ℝ) ≤ 131*rate k

open scoped Classical in
theorem regular_of_bounds (bound : Bounds G) : Interpolate.Regular G := by
  obtain ⟨L,lp,w⟩ := bound
  let g (p : ℕ) := sInf {n | Graph.Universal univ G p n}
  have both : ∀ᶠ p : ℕ in atTop, Interpolate.Least G p (g p) ∧
      rate p / L < g p ∧ (g p:ℝ) ≤ 131*rate p ∧ Regular p := by
    filter_upwards [w,regular] with p z reg
    obtain ⟨N,least,lo,hi⟩ := z
    have e : g p = N := least.csInf_eq
    rw [e]
    exact ⟨least,lo,hi,reg⟩
  obtain ⟨i,ev⟩ := eventually_atTop.mp both
  let D := 786*L
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨g,D,by unfold D;omega,?_⟩
  filter_upwards [eventually_ge_atTop i,logs.eventually
    (eventually_ge_atTop ((2*(D:ℝ)+1)*L))] with p pi lg
  obtain ⟨u,low,_,reg⟩ := ev p pi
  have l := (div_lt_iff₀ (Nat.cast_pos.mpr lp)).mp low
  refine ⟨u,?_,?_⟩
  · have x : (2*(D:ℝ)+1)*p ≤ g p := by
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr lp : (0:ℝ) < L)
      unfold rate at l
      linarith only [l,mul_le_mul_of_nonneg_left (lg.trans reg.upper) (Nat.cast_nonneg p)]
    exact_mod_cast x
  intro k pk kp
  obtain ⟨_,_,h,r⟩ := ev k (pi.trans pk)
  have y : (g k:ℝ) ≤ D*g p := by
    unfold D
    push_cast
    linarith only [h,Dual.half r reg pk kp,l]
  exact_mod_cast y

/-- At the last failing order, the second summand can avoid the points
    and all image colours of any first embedding. -/
theorem extend_at_failure {Y : Type*} [Fintype Y] {H : Y → Y → Prop} {p q k m L r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (fit : p+q ≤ k+1)
    (pos : 1 ≤ m) (least : Interpolate.Least G p m)
    (win : Window H L q (m-1)) (lo : q ≤ m-1)
    (pay : 4*L*(r+(Fintype.card X)^2)*(Fintype.card Y+1)^2*(m-1)^2 ≤ q^3)
    (cut : 2*L*Fintype.card X*(m-1) ≤ q^2) :
    SubBooks.Together G (many H r) k (m-1) := by
  obtain ⟨w,sw,_,force⟩ := Overlay.last_failure hp pos least
  have a : Overlay.Stock G p (m-1) 0 0 := by
    refine ⟨w,sw,?_⟩
    intro c hc U F hu hf
    obtain ⟨g,inj,h⟩ := force c hc
    have e : U = ∅ := card_eq_zero.mp (by omega)
    have f : F = ∅ := card_eq_zero.mp (by omega)
    subst U F
    exact ⟨g,fun _ _ he => inj (mem_univ _) (mem_univ _) he,fun _ => by simp,
      fun x y z u v d => h _ (mem_univ _) _ (mem_univ _) z _ (mem_univ _) _ (mem_univ _) d,
      fun _ _ _ => by simp⟩
  obtain ⟨e,s,_,h⟩ := Damage.held win hq lo pay cut
  have b : Overlay.Stock (many H r) q (m-1) (Fintype.card X) ((Fintype.card X)^2) :=
    ⟨e,s,fun c mt => h c mt r _ (le_refl _)⟩
  exact SubBooks.together_of_joint (Overlay.twin hp hq fit a b)

#print axioms extend_at_failure
end Rainbow.Transfer942
