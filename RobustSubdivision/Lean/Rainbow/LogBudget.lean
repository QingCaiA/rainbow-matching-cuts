import Rainbow.Ordered
import Rainbow.LogSizes
import Rainbow.DegreeBands
import Rainbow.Records

/-! Arithmetic of the probe after the twin class has been identified. -/
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes.Port
variable {N b n h A a t d : ℕ}

lemma int_log (sz : ChainRate.Sizes N a b d A) :
    A*num N ≤ 4*b*a := by
  have big := mul_le_mul_of_nonneg_left (Layer.band_count N) (Nat.cast_nonneg (α := ℝ) A)
  unfold num
  exact_mod_cast (show (A:ℝ)*↑(Nat.log 2 N + 1) ≤ 4*(b:ℝ)*a by linarith only [big,sz.logs])

lemma short_log (sz : ChainRate.Sizes N a b d A) : num N ≤ 4*b := by
  have ab := sz.ab.trans sz.ba
  apply Nat.le_of_mul_le_mul_left _ (sz.ap.trans ab)
  linarith only [int_log sz,Nat.mul_le_mul_left (4*b) ab]

lemma room_cube (sz : ChainRate.Sizes N a b d A) (sqN : N^2 ≤ b^2*a) :
    N^3 ≤ b^4 ∧ A*N ≤ b^3 ∧ A*N*num N ≤ 4*b^3 := by
  have l := Nat.mul_le_mul_left (b^2) sz.width
  have s := Nat.mul_le_mul_right N sqN
  have h : A ≤ b*a := by
    have lg : 0 ≤ Real.log N := by
      by_cases e : N = 0
      · simp [e]
      exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero e)
    exact_mod_cast (show (A:ℝ) ≤ (b:ℝ)*a by
      linarith only [sz.logs,mul_nonneg (Nat.cast_nonneg (α:=ℝ) A) lg])
  refine ⟨?_,?_,?_⟩
  · linarith only [l,s]
  · linarith only [Nat.mul_le_mul_right N h,Nat.mul_le_mul_left b sz.width]
  linarith only [Nat.mul_le_mul_right N (int_log sz),Nat.mul_le_mul_left b sz.width]

lemma choose_probe (sz : ChainRate.Sizes N a b d A) (bn : b ≤ N)
    (th : 5*b^2 < t*h) (hn : h ≤ N) (small : t ≤ b+1)
    (lim : t ≤ 2*(Nat.sqrt A+1)) :
    ∃ j < num N, 4^j*a ≤ b ∧ 4^j*a+1 < t ∧ 4^j*a ≤ Nat.sqrt A+1 ∧ t ≤ 20*(4^j*a) := by
  have ap := sz.ap
  have big : 5*a < t := by
    by_contra! u
    linarith only [th,sz.width,Nat.mul_le_mul u hn]
  let J := (range (num N)).filter (fun j => 4^j*a+1 < t ∧ 4^j*a ≤ Nat.sqrt A+1)
  have zero : 0 ∈ J := mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),
    by simp only [pow_zero,one_mul];omega⟩
  have pos : J.Nonempty := ⟨0,zero⟩
  let j := J.max' pos
  have hj : j ∈ J := J.max'_mem pos
  obtain ⟨u,v,w⟩ := mem_filter.mp hj
  refine ⟨j,mem_range.mp u,by omega,v,w,?_⟩
  by_contra! h
  have hold : 4^(j+1)*a+1 < t ∧ 4^(j+1)*a ≤ Nat.sqrt A+1 := by
    rw [pow_succ',mul_assoc];omega
  have f : j+1 < num N := by
    apply Nat.lt_of_not_ge
    intro hi
    have strict : N < 2^num N := Nat.lt_pow_succ_log_self (by decide) _
    have g := Nat.pow_le_pow_right (show 0 < 2 by decide) hi
    have x := Nat.pow_le_pow_left (show 2 ≤ 4 by decide) (j+1)
    have y := Nat.le_mul_of_pos_right (4^(j+1)) ap
    omega
  exact Nat.not_succ_le_self j (J.le_max' (j+1) (mem_filter.mpr ⟨mem_range.mpr f,hold⟩))

noncomputable def chargeSize (N A h m : ℕ) := N*tip m + A*num N + N*(A/h+1)

lemma probe_cost (sz : ChainRate.Sizes N a b d A) (sqN : N^2 ≤ b^2*a)
    (th : 5*b^2 < t*h) {j : ℕ} (small : t ≤ 20*(4^j*a)) :
    chargeSize N A h (4^j*a) ≤ 30*(units b N j*(4^j*a)) := by
  have bp := sz.ap.trans sz.ab
  have ap := sz.ap
  let m := 4^j*a
  have mp : 1 ≤ m := Nat.mul_pos (by positivity) ap
  have ej : m = (2^j)^2*a := by unfold m;rw [← pow_mul,mul_comm j, pow_mul];norm_num
  have g : b ≤ units b N j*2^j := by
    have h' : b < b/2^j*2^j+2^j := Nat.lt_div_mul_add (show 0 < 2^j by positivity)
    have d : b/2^j+1 ≤ units b N j := Nat.add_le_add (Nat.le_add_right _ _) (by decide)
    linarith only [h',Nat.mul_le_mul_right (2^j) d]
  have gl : b ≤ units b N j*num N := by
    have h' : b < b/num N*num N + num N := Nat.lt_div_mul_add (show 0 < num N from Nat.succ_pos _)
    have d : b/num N+1 ≤ units b N j := Nat.add_le_add (Nat.le_add_left _ _) (by decide)
    linarith only [h',Nat.mul_le_mul_right (num N) d]
  have a0 : b*a ≤ units b N j*m := by
    have hi := Nat.le_self_pow (show (2:ℕ) ≠ 0 by decide) (2^j)
    rw [ej]
    linarith only [Nat.mul_le_mul_right a g,Nat.mul_le_mul_left (units b N j*a) hi]
  have s : N*Nat.sqrt m ≤ units b N j*m := by
    apply Nat.mul_self_le_mul_self_iff.mp
    rw [← sq (N*Nat.sqrt m),← sq (units b N j*m),mul_pow,mul_pow]
    apply le_trans (Nat.mul_le_mul sqN (Nat.sqrt_le' m))
    have x : b^2*a ≤ (units b N j)^2*m := by
      rw [ej]
      have q := Nat.pow_le_pow_left g 2
      rw [mul_pow] at q
      linarith only [Nat.mul_le_mul_right a q]
    linarith only [Nat.mul_le_mul_right m x]
  have t' : N*tip m ≤ 4*(units b N j*m) := by
    have sp : 1 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by simpa using mp)
    unfold tip
    linarith only [s,Nat.mul_le_mul_left N sp]
  have l : A*num N ≤ 4*(units b N j*m) := by linarith only [a0,int_log sz]
  have nA : N ≤ A*num N := sz.order.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have cost : N*(A/h) ≤ 16*(units b N j*m) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 5*b^2*num N from
      Nat.mul_pos (Nat.mul_pos (by decide) (by positivity)) (Nat.succ_pos _))
    have a1 : 5*b^2 ≤ 20*m*h := th.le.trans (Nat.mul_le_mul_right _ small)
    have a2 := Nat.mul_le_mul_right (N*(A/h)*num N) a1
    have a3 := Nat.mul_le_mul_right (20*N*num N*m) (Nat.div_mul_le_self A h)
    have a4 := Nat.mul_le_mul_right (20*m) (room_cube sz sqN).2.2
    have a5 := Nat.mul_le_mul_right (80*b^2*m) gl
    linarith only [a2,a3,a4,a5]
  change chargeSize N A h m ≤ _
  unfold chargeSize
  change N*tip m + A*num N + N*(A/h+1) ≤ 30*(units b N j*m)
  linarith only [nA,l,t',cost,Nat.zero_le (units b N j*m)]

end Rainbow.Diamond
