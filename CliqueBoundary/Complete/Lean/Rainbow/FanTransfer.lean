import Rainbow.LogBudget
import Rainbow.FanTarget

/-! Finite obstruction estimate to exact histograms and least all-tail thresholds. -/
open Finset Filter
noncomputable section
namespace Rainbow.Fans
open Rainbow.Diamond

def Estimate (r P Q : ℕ) : Prop :=
  ∀ {N n b A k : ℕ} {c : Fin n → Fin n → Fin k} {B : Finset (Fin k)},
    n ≤ N → N ≤ A → A*N ≤ b^3 → N^3 ≤ b^4 →
    Caps c univ B b A →
    (P+1000000)*b^2 < mass c univ B →
    ¬Graph.Copy c univ (Target r) →
    ∃ t h : ℕ, 5*b^2 < t*h ∧ h ≤ N ∧ t ≤ b+1 ∧ t ≤ 2*(Nat.sqrt A+1) ∧
      ∀ m : ℕ, 1 ≤ m → m+1 < t → m ≤ Nat.sqrt A+1 → ∀ J : Finset (Fin k),
        (∀ i ∈ J, mass c univ {i} ≤ 2*m) →
        mass c univ J ≤ Q*chargeSize N A h m

def Forced (r k n : ℕ) : Prop :=
  ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c univ (Target r)

noncomputable def amount (P Q : ℕ) := 100*(Q+1)+P+1000000

lemma group_mass {k n : ℕ} {c : Fin n → Fin n → Fin k} {w : Fin k → ℕ}
    (h : Matches w c) {X : Finset (Fin k)} {b : ℕ} (pay : ∀ i ∈ X, w i = b) :
    mass c univ X = X.card*(2*b) := by
  rw [mass_sum]
  exact (sum_congr (s₁ := X) (s₂ := X) rfl
    (fun i hi => (h.2 i).trans (congrArg (2*·) (pay i hi)))).trans (by simp)

theorem one_table {r P Q N n a b d k : ℕ} (result : Estimate r P Q)
    (hk : 1 ≤ k) (hn : 2*k ≤ n) (le : n ≤ N) (bk : b ≤ k)
    (budget : 16*amount P Q*b < k/4) (square : N^2 ≤ b^2*a)
    (s : ChainRate.Sizes N a b d (N^2/k+1)) : Forced r k n := by
  let A := N^2/k+1
  have room : 12*amount P Q*b ≤ k/2 := by
    have le : k/4 ≤ k/2 := by omega
    linarith only [budget,Nat.zero_le (amount P Q*b),le]
  obtain ⟨w,sum,high,ex,⟨X,sx,wx⟩,shelf⟩ :=
    schedule (a := a) hk hn bk (short_log s) room
  refine ⟨w,sum,ex,?_⟩
  intro c hc
  have bp := s.ap.trans s.ab
  have H : Caps c univ X b A := ⟨hc.1,bp,s.cap',fun i =>
    (hc.2 i).le.trans (Nat.mul_le_mul_left 2 ((high i).trans
      (Nat.add_le_add_right (Nat.div_le_div_right (Nat.pow_le_pow_left le 2)) 1))),
    fun i hi => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wx _ hi).le)⟩
  have cost : (P+1000000)*b^2 < mass c univ X := by
    rw [group_mass hc wx,sx]
    unfold amount
    linarith only [Nat.pow_pos bp (n := 2),Nat.zero_le (P*b^2),Nat.zero_le (Q*b^2)]
  by_contra no
  have sq := room_cube s square
  obtain ⟨t,h,th,hs,tb,td,low⟩ := result le s.order sq.2.1 sq.1 H cost no
  obtain ⟨j,jl,jb,jt,jd,small⟩ := choose_probe s (by omega) th hs tb td
  obtain ⟨Y,sy,wy⟩ := shelf j jl jb
  have ap := Nat.mul_pos (by positivity : 0 < (4:ℕ)^j) s.ap
  have lim := low _ ap jt jd Y (fun i hi =>
    (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wy i hi).le))
  rw [group_mass hc wy,sy] at lim
  have fee := Nat.mul_le_mul_left Q (probe_cost s square th small)
  have up : 1 ≤ units b N j := by
    unfold units
    exact le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
  unfold amount at lim
  linarith only [lim,fee,Nat.mul_pos up ap,Nat.zero_le (Q*units b N j*(4^j*a)),
    Nat.zero_le (P*units b N j*(4^j*a))]

theorem interval {r P Q : ℕ} (result : Estimate r P Q) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let N := ⌊ChainRate.rate k/L⌋₊
      2*k ≤ N ∧ ∀ n, 2*k ≤ n → n ≤ N → Forced r k n := by
  obtain ⟨L,lp,r⟩ := ChainRate.square_parameters (16*amount P Q)
  refine ⟨L,lp,?_⟩
  filter_upwards [r] with k h
  obtain ⟨a,b,d,hk,high,bk,room,sq,s⟩ := h
  exact ⟨high,fun n hn le => one_table result hk hn le bk room sq s⟩

def Law (r : ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let R := ((k:ℝ)^4 / Real.log k)^((1:ℝ)/3)
    (2*k ≤ ⌊R/L⌋₊ ∧ ∀ n, 2*k ≤ n → n ≤ ⌊R/L⌋₊ → Forced r k n) ∧
      ∃ N : ℕ, IsLeast {m | Graph.Universal univ (Target r) k m} N ∧
        R/L < N ∧ (N:ℝ) ≤ 131*R

theorem transfer {r P Q : ℕ} (hr : 1 ≤ r) (result : Estimate r P Q) : Law r := by
  obtain ⟨L,lp,h⟩ := interval result
  refine ⟨L,lp,?_⟩
  filter_upwards [h,upper hr,ChainRate.regular] with k lo hi reg
  obtain ⟨N,least,up⟩ := hi
  dsimp only
  rw [← ChainRate.formula reg]
  refine ⟨lo,N,least,?_,up⟩
  obtain ⟨w,sum,_,all⟩ := lo.2 _ lo.1 le_rfl
  have e : ⌊ChainRate.rate k/L⌋₊ < N := by
    by_contra! bad
    have tail : Graph.Universal univ (Target r) k N := least.1
    obtain ⟨c,s,m,no⟩ := tail _ bad w sum
    exact no (all c ⟨s,m⟩)
  exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast e)

end Rainbow.Fans
