import Rainbow.OverlayAbsorb
import Rainbow.Widths

open Filter Finset
namespace Rainbow.Interpolate
open Damage
variable {A B : Type*} [Fintype A] [Fintype B] {G : A → A → Prop} {H : B → B → Prop}
  {L J k n r D : ℕ}

def Least (G : A → A → Prop) (k M : ℕ) :=
  IsLeast {i | Graph.Universal univ G k i} M

/-- A scalar hypothesis on the first summand only. No robust hypothesis. -/
def Regular (G : A → A → Prop) :=
  ∃ (g : ℕ → ℕ) (D : ℕ), 1 ≤ D ∧ ∀ᶠ p : ℕ in atTop,
    Least G p (g p) ∧ (2*D+1)*p ≤ g p ∧
    ∀ k, p ≤ k → k ≤ 3*p → g k ≤ D*g p

theorem cross (g : ℕ → ℕ) {l q : ℕ}
    (start : 1 ≤ l) (big : l ≤ q) (low : g l ≤ n+1)
    (bd : ∀ p ≥ l, ∀ k, p ≤ k → k ≤ 3*p → g k ≤ D*g p)
    (qk : q ≤ k) (kq : k ≤ 3*q) :
    ∃ p, l ≤ p ∧ p ≤ q ∧ g p ≤ n+1 ∧ min (g k) (n+1) ≤ D*g p := by
  let X := (range (q+1)).filter fun i => l ≤ i ∧ g i ≤ n+1
  have pos : X.Nonempty := ⟨l,mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl,low⟩⟩
  let p := X.max' pos
  obtain ⟨h,u,v⟩ := mem_filter.mp (show p ∈ X from max'_mem X pos)
  have le : p ≤ q := Nat.lt_succ_iff.mp (mem_range.mp h)
  refine ⟨p,u,le,v,?_⟩
  by_cases e : p = q
  · exact (min_le_left ..).trans (bd p u _ (by omega) (by omega))
  have bad : n+1 < g (p+1) := by
    by_contra! no
    have w : p+1 ∈ X := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,no⟩
    have : p+1 ≤ p := le_max' X _ w
    omega
  exact (min_le_right ..).trans (bad.le.trans (bd p u _ (by omega) (by omega)))

def Law (G : A → A → Prop) (H : B → B → Prop) :=
  ∃ C E K : ℕ, 1 ≤ C ∧ 1 ≤ E ∧ E ≤ K ∧
    ∀ k ≥ K, ∀ r : ℕ, 1 ≤ r → r*E ≤ k →
    ∃ x y z n : ℕ, Least G k x ∧ Least (many H r) k y ∧
      Least (Overlay.union G (many H r)) k z ∧
      Overlay.Failure (Overlay.union G (many H r)) k n ∧
      n < z ∧ z ≤ min x y ∧ min x y ≤ C*(n+1)

theorem law (a : Regular G) (b : Bridge.Strip H L)
    (cy : Damage.Cyclic H) (up : Routes.Middle H) : Law G H := by
  classical
  obtain ⟨g,D,dp,u⟩ := a
  obtain ⟨l,base⟩ := eventually_atTop.1 (u.and (eventually_ge_atTop 1))
  have lp := (base l le_rfl).2
  let J := Bridge.cost L (Fintype.card A) (Fintype.card B)
  have jp : 1 ≤ J := by unfold J Bridge.cost;omega
  let T := D*J
  have tp : 1 ≤ T := Nat.mul_pos dp jp
  let E := (2*T)^2
  have ep : 1 ≤ E := by unfold E;exact show 0 < _ from by positivity
  have tend : Tendsto (fun k : ℕ => k/2) atTop atTop := by
    apply tendsto_atTop.2
    intro i
    filter_upwards [eventually_ge_atTop (2*i)] with k h
    omega
  obtain ⟨K,ev⟩ := eventually_atTop.1 ((tend.eventually b).and (many_upper cy up))
  refine ⟨12289*T*D,E,K+2*l+g l+(2*T)^3+E,show 0 < _ from by positivity,ep,by omega,?_⟩
  intro k hk r rp fit
  have lq : l ≤ k/2 := by omega
  have kp : 1 ≤ k/2 := by omega
  have rk : r ≤ k := (Nat.le_mul_of_pos_right r ep).trans fit
  obtain ⟨w,top⟩ := ev k (by omega)
  let R := joint k r
  let n := ⌊R/J⌋₊
  have jt : J ≤ T := Nat.le_mul_of_pos_left _ dp
  have small : r*(2*J)^2 ≤ k :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 jt) 2)).trans fit
  have wide : (2*J)^3 ≤ k :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 jt) 3).trans (by omega)
  obtain ⟨lo,hi,paid⟩ := joint_floor jp wide rp small
  change 2*k ≤ n at lo
  have strong : D*(2*k) ≤ n := by
    have low := (joint_floor tp (by omega : (2*T)^3 ≤ k) rp fit).1
    have pos : (0:ℝ) < T := Nat.cast_pos.mpr tp
    have z := (le_div_iff₀ pos).mp ((Nat.cast_le.mpr low).trans
      (Nat.floor_le (div_nonneg (joint_pos ..) pos.le)))
    apply Nat.le_floor
    rw [le_div_iff₀ (Nat.cast_pos.mpr jp : (0:ℝ) < J)]
    simpa only [Nat.cast_mul,T,mul_assoc,mul_left_comm,mul_comm] using z
  obtain ⟨p,pl,pq,x,y⟩ := cross (D:=D) (n:=n) g lp lq (by omega)
    (fun i h => (base i h).1.2.2) (by omega : k/2 ≤ k) (by omega)
  have m : 2*k < g p := by
    have first : D*(2*k) < g k := by
      have h := (base k (by omega)).1.2.1
      linarith only [h,show 1 ≤ k by omega]
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le (lt_min first (by omega)) y) (Nat.zero_le _)
  have z : g p - 1 ≤ n := by omega
  obtain ⟨room,area,cut⟩ := Bridge.pay (show Bridge.cost L (Fintype.card A) (Fintype.card B) ≤ J from le_rfl)
    rp (le_refl r) kp lo hi paid
  have win := w (g p - 1) (by omega)
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left z 3)).trans room)
  rw [one_mul] at area cut
  have first := (base k (by omega)).1.1
  obtain ⟨fail,Z,hz,under,le,other⟩ := Overlay.absorb (by omega : 1 ≤ p) kp
    (by omega) (by omega) (base p pl).1.1 first.1 win (by omega)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left z 2)).trans area)
    ((Nat.mul_le_mul_left _ z).trans cut)
  obtain ⟨N,ok,ub⟩ := top r rp rk
  have ex : ∃ i, Graph.Universal univ (many H r) k i := ⟨N,ok⟩
  let Y := Nat.find ex
  have ly : Least (many H r) k Y := Nat.isLeast_find ex
  refine ⟨g k,Y,Z,g p-1,first,ly,hz,fail,by omega,le_min le (other Y ly.1),?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ g p)]
  have yb : Y ≤ 12289*T*(n+1) := by
    have yy : (Y:ℝ) ≤ 12289*R := (Nat.cast_le.mpr (Nat.find_min' ex ok)).trans ub
    have f : R < ((n:ℝ)+1)*J :=
      (div_lt_iff₀ (Nat.cast_pos.mpr jp)).mp (Nat.lt_floor_add_one _)
    have j : (J:ℝ) ≤ T := Nat.cast_le.mpr jt
    have ans : (Y:ℝ) ≤ 12289*T*((n:ℝ)+1) := by
      linarith only [yy,f,mul_le_mul_of_nonneg_right j (by positivity : (0:ℝ) ≤ n+1)]
    exact_mod_cast ans
  rw [mul_assoc (12289*T)]
  apply le_trans _ (Nat.mul_le_mul_left _ y)
  rcases le_total (g k) (n+1) with h|h
  · rw [min_eq_left h]
    exact (min_le_left ..).trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [min_eq_right h]
  exact (min_le_right ..).trans yb
end Rainbow.Interpolate

