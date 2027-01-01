import Rainbow.Passage
import Rainbow.BatchB2

open Finset Filter
noncomputable section
namespace Rainbow.Diamond
open ChainRate Damage
variable {k n p D L s A : ℕ}

/-- The cut and all banned colours together use at most one new colour class. -/
lemma damage_window (hk : 1 ≤ k) (lo : 2*k ≤ n) (win : Resilient k n A)
    (fit : 3*s*n^2 ≤ A*k) : Overlay.Stock Target k n s s := by
  obtain ⟨w,sum,cap,_,test⟩ := win
  refine ⟨w,sum,?_⟩
  intro c hc U F hu hf
  let Z (x y : Fin n) := x ∈ U ∨ y ∈ U
  let E := spoil c F Z
  have sym (x y) : E x y ↔ E y x := by
    unfold E spoil Z
    rw [hc.1 x y,show (x ∈ U ∨ y ∈ U) ↔ (y ∈ U ∨ x ∈ U) from or_comm]
  have drop : load univ Z ≤ 2*s*n := by
    unfold load Z
    rw [vertex_volume]
    linarith only [Nat.mul_le_mul hu (Nat.sub_le n 1),Nat.mul_le_mul (Nat.sub_le n U.card) hu]
  have massF : mass c univ F ≤ s*(2*(n^2/k+1)) :=
    (mass_bound c univ F _ (fun i _ => (hc.2 i).le.trans
      (Nat.mul_le_mul_left 2 (cap i)))).trans (Nat.mul_le_mul_right _ hf)
  have pay : load univ E ≤ 2*A := by
    apply le_trans (combined_cost c univ F Z)
    apply le_trans (Nat.add_le_add drop massF)
    apply Nat.le_of_mul_le_mul_right _ hk
    have a : n*k ≤ n^2 := by rw [sq];exact Nat.mul_le_mul_left n (by omega)
    have b : k ≤ n^2 := by have := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n;omega
    linarith only [Nat.mul_le_mul_left s a,Nat.mul_le_mul_left s b,
      Nat.mul_le_mul_left s (Nat.div_mul_le_self (n^2) k),fit]
  obtain ⟨f,i,_,h,g,t⟩ := recover (c := c) (F := F) (Z := Z) (test c hc E sym pay)
  refine ⟨f,i,fun x => mem_sdiff.mpr ⟨mem_univ _,?_⟩,h,g⟩
  obtain ⟨y,e⟩ := incident x
  exact fun l => t x y e (.inl l)

lemma compare_rates (reg : Regular k) (small : Regular p) (pk : p ≤ k)
    (kp : k ≤ D*p) (dp : 1 ≤ D) : rate k ≤ (D:ℝ)^2*rate p := by
  have pl : 0 < Real.log p := lt_of_lt_of_le zero_lt_one small.lower
  have po : 0 ≤ rate p := zero_le_one.trans small.one
  have ko : 0 ≤ rate k := zero_le_one.trans reg.one
  have log : Real.log p ≤ Real.log k :=
    Real.log_le_log (Nat.cast_pos.mpr small.pos) (Nat.cast_le.mpr pk)
  have le : (k:ℝ) ≤ D*p := by exact_mod_cast kp
  have pd : (1:ℝ) ≤ D := by exact_mod_cast dp
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_right _ pl
  rw [mul_pow,← pow_mul,mul_assoc,Dual.rate_cube small]
  have x := pow_le_pow_left₀ (Nat.cast_nonneg k) le 4
  rw [mul_pow] at x
  exact (mul_le_mul_of_nonneg_left log (by positivity : 0 ≤ rate k ^ 3)).trans
    ((Dual.rate_cube reg).le.trans (x.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ pd (by decide)) (by positivity))))

theorem interval (s : ℕ) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ k : ℕ in atTop, 2*k ≤ ⌊rate k/J⌋₊ ∧
      ∀ n, 2*k ≤ n → n ≤ ⌊rate k/J⌋₊ →
      ∃ A : ℕ, 3*s*n^2 ≤ A*k ∧ Resilient k n A := by
  obtain ⟨L,lp,par⟩ := square_parameters (16*amount coefficient)
  let P := 3*s+1
  let D := 2*P
  let J := D^2*L
  have pp : 0 < P := Nat.succ_pos _
  have dp : 1 ≤ D := by unfold D;omega
  have jp : 0 < J := by unfold J;positivity
  have tend : Tendsto (fun k : ℕ => k/P) atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop (i*P)] with k h
    exact (Nat.le_div_iff_mul_le pp).mpr h
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨J,jp,?_⟩
  filter_upwards [tend.eventually par,tend.eventually regular,regular,
    logs.eventually (eventually_ge_atTop (2*(J:ℝ)))] with k h small reg lg
  let p := k/P
  let N := ⌊rate p/L⌋₊
  obtain ⟨a,b,d,hp,_,bk,save,sq,sz⟩ := h
  have pk : p ≤ k := Nat.div_le_self _ _
  have kp : k ≤ D*p := by
    have w : k < k/P*P+P := Nat.lt_div_mul_add pp
    change k < p*P+P at w
    have y : P ≤ p*P := Nat.le_mul_of_pos_left _ hp
    unfold D
    linarith only [w,y]
  have cmp := compare_rates reg small pk kp dp
  have high : ⌊rate k/J⌋₊ ≤ N := by
    apply Nat.floor_mono
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr jp) (Nat.cast_pos.mpr lp)]
    change rate k * L ≤ rate p * (J:ℝ)
    unfold J
    push_cast
    linarith only [mul_le_mul_of_nonneg_right cmp (Nat.cast_nonneg L)]
  refine ⟨?_,?_⟩
  · apply Nat.le_floor
    rw [le_div_iff₀ (Nat.cast_pos.mpr jp)]
    unfold rate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (lg.trans reg.upper) (Nat.cast_nonneg k)]
  intro n hn hi
  have le := hi.trans high
  let A := N^2/p+1
  refine ⟨A,?_,one_table hp pk hn le bk save sq sz⟩
  have cap : n^2 ≤ A*p := by
    have e : N^2 < N^2/p*p+p := Nat.lt_div_mul_add (show 0 < p from hp)
    apply le_trans (Nat.pow_le_pow_left le 2)
    unfold A
    linarith only [e]
  have fit : 3*s*p ≤ k :=
    (Nat.mul_le_mul_right p (show 3*s ≤ P from Nat.le_succ _)).trans (Nat.mul_div_le _ _)
  linarith only [Nat.mul_le_mul_left (3*s) cap,Nat.mul_le_mul_left A fit]

theorem robust_interval (s : ℕ) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ k : ℕ in atTop, 2*k ≤ ⌊rate k/J⌋₊ ∧
      ∀ n, 2*k ≤ n → n ≤ ⌊rate k/J⌋₊ → Overlay.Stock Target k n s s := by
  obtain ⟨J,pos,h⟩ := interval s
  refine ⟨J,pos,?_⟩
  filter_upwards [h,regular] with k z r
  refine ⟨z.1,?_⟩
  intro n lo hi
  obtain ⟨A,fit,proof⟩ := z.2 n lo hi
  exact damage_window r.pos lo proof fit

end Rainbow.Diamond
