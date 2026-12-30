import Rainbow.FiveClique
import Mathlib.Data.Nat.Log
/-! List of requested payments. The unused labels take the exact remainder. -/
open Finset
noncomputable section
namespace Rainbow.Pent
open scoped Classical
variable {k n b : ℕ}

lemma reserve (J : Finset ℕ) (v f : ℕ → ℕ) (fit : (∑ j ∈ J, f j) ≤ k)
    (cap : ∀ j ∈ J, v j ≤ b) :
    ∃ (T : Finset (Fin k)) (w : Fin k → ℕ), T.card = ∑ j ∈ J, f j ∧
      (∀ i ∈ T, w i ≤ b) ∧ ∀ j ∈ J, ∃ X ⊆ T, X.card = f j ∧ ∀ i ∈ X, w i = v j := by
  induction J using Finset.induction_on with
  | empty => exact ⟨∅,fun _ => 0,by simp⟩
  | @insert a J h ih =>
    rw [sum_insert h] at fit ⊢
    obtain ⟨T,w,size,good,old⟩ := ih (by omega) (fun j m => cap j (mem_insert_of_mem m))
    obtain ⟨Y,yt,cy⟩ := exists_subset_card_eq (s := Tᶜ) (n := f a)
      (by rw [card_compl,Fintype.card_fin];omega)
    let w' (i : Fin k) := if i ∈ Y then v a else w i
    have fresh (i) (hi : i ∈ T) : w' i = w i :=
      if_neg fun u => mem_compl.mp (yt u) hi
    refine ⟨Y ∪ T,w',?_,?_,?_⟩
    · rw [card_union_of_disjoint (disjoint_left.mpr fun _ m => mem_compl.mp (yt m)),cy,size]
    · intro i hi
      rcases mem_union.mp hi with e|e
      · rw [show w' i = v a from if_pos e]
        exact cap _ (mem_insert_self ..)
      rw [fresh _ e]
      exact good _ e
    intro j hj
    rcases mem_insert.mp hj with rfl|u
    · exact ⟨Y,subset_union_left,cy,fun i hi => if_pos hi⟩
    obtain ⟨X,x,eq,all⟩ := old _ u
    exact ⟨X,x.trans subset_union_right,eq,fun i hi => (fresh _ (x hi)).trans (all i hi)⟩

theorem give (hk : 1 ≤ k) (hn : 2*k ≤ n) (hb : b ≤ k)
    (J : Finset ℕ) (v f : ℕ → ℕ) (fit : (∑ j ∈ J, f j) ≤ k/2)
    (cap : ∀ j ∈ J, v j ≤ b) :
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ j ∈ J, ∃ X : Finset (Fin k), X.card = f j ∧ ∀ i ∈ X, w i = v j := by
  obtain ⟨T,w,sz,good,paid⟩ := reserve J v f (fit.trans (Nat.div_le_self _ _)) cap
  let r := k - T.card
  have rp : 0 < r := by unfold r;omega
  have rk : k ≤ 2*r := by unfold r;omega
  have tr : Tᶜ.card = r := by rw [card_compl,Fintype.card_fin]
  let R := n.choose 2 - ∑ i ∈ T, w i
  obtain ⟨S,st,sc⟩ := exists_subset_card_eq (s := Tᶜ) (n := R%r) (by rw [tr]; exact (Nat.mod_lt _ rp).le)
  have low : (∑ i ∈ T, w i) ≤ n.choose 2 := by
    apply le_trans (Book.times T _ good)
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_right_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have small : b ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have large : R/r ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk]
    calc
      _ ≤ (R/r)*(2*r) := Nat.mul_le_mul_left _ rk
      _ = 2*(r*(R/r)) := by ring
      _ ≤ 2*R := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ 2*(n*(n-1)/2) := by rw [← Nat.choose_two_right]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ n*(n-1) := Nat.mul_div_le _ _
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  let u := fun i => if i ∈ T then w i else R/r + if i ∈ S then 1 else 0
  have first (i) (hi : i ∈ T) : u i = w i := if_pos hi
  have last : (∑ i ∈ Tᶜ, u i) = R := by
    calc
      _ = ∑ i ∈ Tᶜ, (R/r + if i ∈ S then 1 else 0) :=
        sum_congr rfl fun i hi => if_neg (mem_compl.mp hi)
      _ = r*(R/r)+R%r := by
        rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr st]
        simp [tr,sc]
      _ = R := Nat.div_add_mod _ _
  have sum : (∑ i, u i) = n.choose 2 := by
    rw [← sum_add_sum_compl T, last,sum_congr (s₁ := T) (s₂ := T) rfl first]
    exact Nat.add_sub_of_le low
  refine ⟨u,sum,?_,any_budget hk u sum,?_⟩
  · intro i
    by_cases h : i ∈ T
    · rw [first i h];exact (good _ h).trans (small.trans (Nat.le_succ _))
    unfold u
    rw [if_neg h]
    split <;> omega
  intro j hj
  obtain ⟨X,xt,t,all⟩ := paid j hj
  exact ⟨X,t,fun i hi => (first i (xt hi)).trans (all i hi)⟩

noncomputable def num (n : ℕ) := Nat.log 2 n + 1
noncomputable def units (b n j : ℕ) := b/2^j + b/num n + 2

lemma halving (l b : ℕ) : (∑ j ∈ range l, b/2^j) ≤ 2*b := by
  induction l generalizing b with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ',pow_zero,Nat.div_one]
    have h : (∑ i ∈ range l, b/2^(i+1)) = ∑ i ∈ range l, (b/2)/2^i := by
      apply sum_congr rfl
      intro i _
      rw [Nat.div_div_eq_div_mul,pow_succ']
    rw [h]
    have := ih (b/2)
    omega

theorem schedule {a C : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n) (hb : b ≤ k) {N : ℕ}
    (short : num N ≤ 4*b) (room : 12*C*b ≤ k/2) :
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      (∃ X : Finset (Fin k), X.card = C*b ∧ ∀ i ∈ X, w i = b) ∧
      ∀ j < num N, 4^j*a ≤ b → ∃ X : Finset (Fin k),
        X.card = C*units b N j ∧ ∀ i ∈ X, w i = 4^j*a := by
  let J := insert (num N) ((range (num N)).filter fun j => 4^j*a ≤ b)
  let v j := if j = num N then b else 4^j*a
  let f j := if j = num N then C*b else C*units b N j
  have total : (∑ j ∈ range (num N), units b N j) ≤ 11*b := by
    unfold units
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_range]
    have := halving (num N) b
    have := Nat.mul_div_le b (num N)
    omega
  have cost : (∑ j ∈ J, f j) ≤ k/2 := by
    have no : num N ∉ (range (num N)).filter (fun j => 4^j*a ≤ b) := by simp
    unfold J
    rw [sum_insert no]
    have bound : (∑ j ∈ (range (num N)).filter (fun j => 4^j*a ≤ b), f j)
        ≤ ∑ j ∈ range (num N), C*units b N j := by
      apply le_trans _ (sum_le_sum_of_subset (filter_subset (fun j => 4^j*a ≤ b) (range (num N))))
      apply sum_le_sum
      intro j h
      have ne := (mem_range.mp (mem_filter.mp h).1).ne
      exact (if_neg ne).le
    rw [← mul_sum] at bound
    have old : f (num N) = C*b := if_pos rfl
    rw [old]
    linarith only [bound,Nat.mul_le_mul_left C total,room]
  have cap (j) (h : j ∈ J) : v j ≤ b := by
    rcases mem_insert.mp h with h|h
    · exact (if_pos h).le
    exact (if_neg (mem_range.mp (mem_filter.mp h).1).ne).le.trans (mem_filter.mp h).2
  obtain ⟨w,h,g,ex,paid⟩ := give hk hn hb J v f cost cap
  have u := paid _ (mem_insert_self ..)
  simp only [f,v,if_true] at u
  refine ⟨w,h,g,ex,u,?_⟩
  intro j hj ha
  have r := paid j (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hj,ha⟩))
  simpa only [f,v,if_neg hj.ne] using r

end Rainbow.Pent
