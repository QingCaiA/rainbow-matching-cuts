import Rainbow.Spines
/-! The weight of a potential leaf is its degree. Restricting to leaves
no heavier than the centre is what cancels the centre degree. -/
noncomputable section
open Finset
namespace Rainbow.Fans
open Book
open scoped Classical
variable {V J : Type*} {T : Finset V} {W : Finset J} {R : V → J → Prop}
  {d : V → ℕ} {C : ℕ}

def load (T : Finset V) (d : V → ℕ) (P : V → Prop) := ∑ i ∈ sel T P, d i

lemma exchange (T : Finset V) (W : Finset J) (d : V → ℕ) (R : V → J → Prop) :
    ∑ v ∈ T, d v * count W (R v) = ∑ j ∈ W, load T d (fun v => R v j) := by
  simp only [load,count,sel,card_eq_sum_ones,sum_filter,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]

def active (T : Finset V) (R : V → J → Prop) (d : V → ℕ) (C : ℕ) (v : V) (j : J) :=
  R v j ∧ (∑ u ∈ T, d u) ≤ 2*C*load T d (fun u => R u j ∧ d u ≤ d v)

lemma low_column (T : Finset V) (R : V → J → Prop) (d : V → ℕ) (C : ℕ) (j : J) :
    2*C*load T d (fun v => R v j ∧ ¬ active T R d C v j) ≤ ∑ v ∈ T, d v := by
  let S := sel T fun v => R v j ∧ ¬ active T R d C v j
  change 2*C*(∑ v ∈ S, d v) ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨v,hv,hi⟩ := exists_max_image S d h
  obtain ⟨_,r,b⟩ := mem_sel.mp hv
  apply le_trans _ (le_of_not_ge fun e => b ⟨r,e⟩)
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset fun u hu =>
    mem_sel.mpr ⟨(mem_sel.mp hu).1,(mem_sel.mp hu).2.1,hi u hu⟩)

lemma pivot (non : 0 < ∑ v ∈ T, d v) (dense : ∀ v ∈ T, W.card ≤ C*count W (R v)) :
    ∃ v ∈ T, W.card ≤ 2*C*count W (active T R d C v) := by
  let F (v j) := R v j ∧ ¬active T R d C v j
  have cost : 2*C*(∑ v ∈ T, d v*count W (F v)) ≤ W.card*(∑ v ∈ T, d v) := by
    rw [exchange,mul_sum]
    exact times W _ (fun j _ => low_column T R d C j)
  by_contra! no
  have e : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h|h
    · simp [h] at non
    exact h
  have step (v) (hv : v ∈ T) : W.card + 1 ≤ 2*C*count W (F v) := by
    have y : count W (R v) ≤ count W (active T R d C v) + count W (F v) := by
      apply le_trans _ (card_union_le ..)
      exact card_le_card fun j h => mem_union.mpr
        (if k : active T R d C v j then .inl (mem_sel.mpr ⟨(mem_sel.mp h).1,k⟩)
         else .inr (mem_sel.mpr ⟨(mem_sel.mp h).1,(mem_sel.mp h).2,k⟩))
    linarith only [dense v hv,no v hv,Nat.mul_le_mul_left C y]
  have sum : (W.card+1)*(∑ v ∈ T,d v) ≤ 2*C*(∑ v ∈ T,d v * count W (F v)) := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun v hv => by linarith only [Nat.mul_le_mul_right (d v) (step v hv)]
  linarith only [sum,cost,non]

/-- A stage of a greedy star has stopped. All low-weight leaves that
preserve a 1/(4C) fraction of U are unavailable. -/
lemma stuck_load {v : V} {U : Finset J} {B : Finset V}
    (positive : 0 < U.card)
    (rich : ∀ j ∈ U, active T R d C v j)
    (blocked : ∀ u ∈ T, d u ≤ d v → U.card ≤ 4*C*count U (R u) → u ∈ B) :
    (∑ i ∈ T,d i) ≤ 4*C*(∑ u ∈ B, d u) := by
  let F (u j) := R u j ∧ d u ≤ d v
  have low : U.card * (∑ i ∈ T,d i) ≤ 2*C*(∑ i ∈ T,d i*count U (F i)) := by
    rw [exchange,Finset.mul_sum (s := U)]
    exact below U _ (fun j hj => (rich j hj).2)
  have tall (i) (hi : i ∈ T) :
      4*C*(d i*count U (F i)) ≤ d i*U.card + 4*C*U.card*(if i ∈ B then d i else 0) := by
    by_cases z : i ∈ B
    · rw [if_pos z]
      have cap : count U (F i) ≤ U.card := card_le_card (fun _ h => (mem_sel.mp h).1)
      linarith only [Nat.mul_le_mul_left (4*C*d i) cap,Nat.zero_le (d i*U.card)]
    rw [if_neg z,mul_zero,add_zero]
    have k : 4*C*count U (F i) ≤ U.card := by
      by_cases small : d i ≤ d v
      · have upper : 4*C*count U (R i) ≤ U.card :=
          le_of_not_ge fun h => z (blocked i hi small h)
        exact (Nat.mul_le_mul_left _ (smaller fun _ _ h => h.1)).trans upper
      have nil : sel U (F i) = ∅ :=
        eq_empty_iff_forall_not_mem.mpr fun _ h => small (mem_sel.mp h).2.2
      simp [count,nil]
    linarith only [Nat.mul_le_mul_left (d i) k]
  have h := sum_le_sum tall
  rw [← mul_sum,sum_add_distrib,← sum_mul,← mul_sum,sum_ite_mem] at h
  have sub := sum_le_sum_of_subset (f := d) (show T ∩ B ⊆ B from inter_subset_right)
  apply Nat.le_of_mul_le_mul_left _ positive
  linarith only [h,low,Nat.mul_le_mul_left (4*C*U.card) sub]

end Rainbow.Fans
