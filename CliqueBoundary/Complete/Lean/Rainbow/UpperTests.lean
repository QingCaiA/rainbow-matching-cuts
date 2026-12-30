import Rainbow.Capacity
import Rainbow.PacketPlan
import Rainbow.ModuleColor
import Rainbow.Orders

/-! From structural obstructions to statements at every sufficiently large order. -/
noncomputable section
namespace Rainbow.Crown
open Finset Routes Filter
open scoped Classical

variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W} {p k n : ℕ}

def Least (G : W → W → Prop) (k N : ℕ) :=
  IsLeast {m | Graph.Universal univ G k m} N

def LogUpper (G : W → W → Prop) :=
  ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, Least G k N ∧ (N:ℝ) ≤ 131 * ChainRate.rate k

def Below (G : W → W → Prop) :=
  ∀ D : ℝ, ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, Least G k N ∧ D*N < cubeScale k

theorem simultaneous (hk : ChainRate.Regular k) (hn : 130*ChainRate.rate k ≤ n)
    (w : Fin k → ℕ) (hw : (∑ i, w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ (a b : E → W), (∀ i, a i ≠ b i) → Graph.Copy c univ (Adj a b) → Feasible a b := by
  obtain ⟨_,_,sz,_,_,_,plan,room,pay⟩ := ChainRate.plan hk hn w hw
  obtain ⟨c,h,Y,T⟩ := module_realize hk.pos sz plan room pay
  exact ⟨c,h,fun _ _ ne => necessary ne h.1 T⟩

theorem log_upper (ne : ∀ i, a i ≠ b i) (no : ¬ Feasible a b) :
    LogUpper (Adj a b) := by
  filter_upwards [ChainRate.regular] with k hk
  have h : Graph.Universal univ (Adj a b) k ⌈130*ChainRate.rate k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,⟨s,m⟩,r⟩ := simultaneous (E := E) (W := W) hk
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
    exact ⟨c,s,m,fun cp => no (r a b ne cp)⟩
  have ex : ∃ N, Graph.Universal univ (Adj a b) k N := ⟨_,h⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  apply (Nat.cast_le.mpr (Nat.find_min' ex h)).trans
  have pos := hk.one
  linarith only [pos,Nat.ceil_lt_add_one (show 0 ≤ 130*ChainRate.rate k by linarith)]

theorem rate_gap (C : ℝ) : ∀ᶠ k : ℕ in atTop, C*ChainRate.rate k < cubeScale k := by
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ChainRate.regular,logs.eventually (eventually_gt_atTop (C^3))] with k h big
  have kp : 0 < (k:ℝ) := by exact_mod_cast h.pos
  have pos : 0 < ChainRate.unit k := by linarith only [h.big]
  by_contra! bad
  have zero : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  have cube := pow_le_pow_left₀ zero bad 3
  rw [cubeScale_pow,mul_pow,ChainRate.rate,mul_pow] at cube
  have strict := mul_lt_mul_of_pos_right big (show 0 < (k:ℝ)^3 * ChainRate.unit k^3 by positivity)
  linarith only [strict,cube,congrArg (fun u => (k:ℝ)^3*u) h.eq]

theorem LogUpper.below {G : W → W → Prop} (h : LogUpper G) : Below G := by
  intro D
  filter_upwards [h,rate_gap (max D 0 * 131)] with k hk gap
  obtain ⟨N,least,up⟩ := hk
  refine ⟨N,least,?_⟩
  rw [mul_assoc] at gap
  exact (mul_le_mul (le_max_left _ _) up (by positivity) (le_max_right _ _)).trans_lt gap

theorem five_upper (ne : ∀ i, a i ≠ b i) {U : Finset W}
    (cl : Clique a b U) (size : 5 ≤ U.card) : LogUpper (Adj a b) :=
  log_upper ne fun fit => by have := fit.bound ne cl; omega

end Rainbow.Crown
