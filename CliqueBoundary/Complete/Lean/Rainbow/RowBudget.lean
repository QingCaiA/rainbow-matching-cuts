import Rainbow.StarSums
import Rainbow.SortTuple
import Mathlib.Algebra.BigOperators.Fin
/-! Exact quotas for nested rows. The row lengths depend on the given vector. -/
noncomputable section
namespace Rainbow.Stairs
open Finset
variable {x y k n Q : ℕ}

noncomputable def part {U : Type*} [Fintype U] (a : U → Fin k) (d : U → ℕ) (i : Fin k) :=
  ∑ j, if a j = i then d j else 0

lemma part_total {U : Type*} [Fintype U] (a : U → Fin k) (d : U → ℕ) :
    ∑ i, part a d i = ∑ j, d j := by
  unfold part
  rw [sum_comm]
  simp

lemma split_small (hk : 0 < k) (hy : 0 < y) (w : Fin k → ℕ) (I : Finset (Fin k))
    (S : Finset (Fin x)) (room : (∑ i ∈ I, (w i / y + 1)) ≤ S.card) :
    ∃ (a : Fin x → Fin k) (d : Fin x → ℕ), (∀ j, d j ≤ y) ∧
      ∀ i, (∑ j ∈ S, if a j = i then d j else 0) = if i ∈ I then w i else 0 := by
  induction I using Finset.induction_on generalizing S with
  | empty => exact ⟨fun _ => ⟨0,hk⟩,fun _ => 0,by simp⟩
  | @insert i I hi ih =>
    rw [sum_insert hi] at room
    obtain ⟨T,ts,sz⟩ := exists_subset_card_eq (s := S) (n := w i / y) (by omega)
    have sc := card_sdiff ts
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (S \ T).card by omega)
    have vs := (mem_sdiff.mp hv).1
    have vt := (mem_sdiff.mp hv).2
    let U := insert v T
    have us : U ⊆ S := insert_subset vs ts
    obtain ⟨a,d,bd,p⟩ := ih (S \ U) (by
      rw [card_sdiff us,show U = insert v T from rfl,card_insert_of_not_mem vt]
      omega)
    let f (j : Fin x) := if j = v then w i % y else y
    have pay : (∑ j ∈ U, f j) = w i := by
      rw [show U = insert v T from rfl,sum_insert vt]
      have e : (∑ j ∈ T, f j) = ∑ _ ∈ T, y := sum_congr rfl fun j hj =>
        if_neg (show j ≠ v from fun h => vt (h ▸ hj))
      rw [e,sum_const,sz,smul_eq_mul,show f v = w i%y from if_pos rfl,mul_comm,add_comm]
      exact Nat.div_add_mod _ _
    refine ⟨fun j => if j ∈ U then i else a j,fun j => if j ∈ U then f j else d j,?_,?_⟩
    · intro j
      simp only [f]
      split_ifs <;> first | exact le_rfl | exact bd j | exact (Nat.mod_lt _ hy).le
    intro b
    rw [← sdiff_union_of_subset us,sum_union sdiff_disjoint]
    have l : (∑ j ∈ S \ U, if (if j ∈ U then i else a j) = b then
        (if j ∈ U then f j else d j) else 0) = ∑ j ∈ S \ U, if a j = b then d j else 0 :=
      sum_congr rfl fun j hj => by simp only [if_neg (mem_sdiff.mp hj).2]
    have r : (∑ j ∈ U, if (if j ∈ U then i else a j) = b then
        (if j ∈ U then f j else d j) else 0) = ∑ j ∈ U, if i = b then f j else 0 :=
      sum_congr rfl fun j hj => by simp only [if_pos hj]
    rw [l,r,p]
    by_cases e : i = b
    · subst b; simp [hi,pay]
    simp [e,Ne.symm e]

lemma sorted_rows (hk : 1 ≤ k) (hy : y = 400000*k) (hx : y ≤ x)
    (w : Fin k → ℕ) (I : Finset (Fin k)) (small : ∀ i ∈ I, w i < 100000*x) :
    ∃ (a : Fin x → Fin k) (d : Fin x → ℕ), Monotone d ∧ (∀ j, d j ≤ y) ∧
      ∀ i, part a d i = if i ∈ I then w i else 0 := by
  have yp : 0 < y := by omega
  have fit : (∑ i ∈ I, (w i / y + 1)) ≤ (univ : Finset (Fin x)).card := by
    have t : (∑ i ∈ I, (w i/y+1)*y) ≤ ∑ _ ∈ I, (100000*x+y) := by
      apply sum_le_sum
      intro i hi
      rw [add_mul,one_mul]
      exact Nat.add_le_add_right ((Nat.div_mul_le_self ..).trans (small i hi).le) _
    rw [← sum_mul,sum_const,smul_eq_mul] at t
    have sk : I.card ≤ k := (card_le_univ I).trans (Fintype.card_fin _).le
    rw [card_univ,Fintype.card_fin]
    apply Nat.le_of_mul_le_mul_right _ yp
    apply t.trans
    apply (Nat.mul_le_mul sk (Nat.add_le_add_left hx (100000*x))).trans
    rw [hy]
    linarith only [Nat.zero_le (k*x)]
  obtain ⟨a,d,b,p⟩ := split_small hk yp w I univ fit
  obtain ⟨e,order⟩ := Tuple.sorted_perm d
  refine ⟨a ∘ e,d ∘ e,order,fun j => b _,fun i => ?_⟩
  exact (Equiv.sum_comp e (fun j => if a j=i then d j else 0)).trans (p i)

lemma large_jobs (hk : 1 ≤ k) (f : Fin y → ℕ) (S : Finset (Fin y))
    (high : ∀ j, f j ≤ n) (reserve : k*(Q+n) < x.choose 2)
    (w : Fin k → ℕ) (stable : ∀ i, w i = 0 ∨ Q ≤ w i)
    (total : (∑ i, w i) = x.choose 2 + ∑ j ∈ S, f j) :
    ∃ (b : Fin y → Fin k) (u : Fin k → ℕ), (∀ i, u i = 0 ∨ Q ≤ u i) ∧
      (∑ i, u i) = x.choose 2 ∧ ∀ i, w i = u i + (∑ j ∈ S, if b j = i then f j else 0) := by
  induction S using Finset.induction_on generalizing w with
  | empty => exact ⟨fun _ => ⟨0,hk⟩,w,stable,by simpa using total,by simp⟩
  | @insert j S hj ih =>
    rw [sum_insert hj] at total
    obtain ⟨p,hp⟩ : ∃ p, Q+n < w p := by
      by_contra! bad
      have l := sum_le_sum (s := univ) (fun i _ => bad i)
      rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at l
      omega
    let g (i : Fin k) := if i = p then w i - f j else w i
    have cut (i) : w i = g i + if p = i then f j else 0 := by
      by_cases h : i = p
      · subst i; simp [g,Nat.sub_add_cancel (show f j ≤ w p from (high j).trans (by omega))]
      simp [g,h,Ne.symm h]
    have st (i) : g i = 0 ∨ Q ≤ g i := by
      by_cases h : i = p
      · subst i; right; simp only [g,if_true]; have := high j; omega
      simpa [g,h] using stable i
    have sub : (∑ i, g i) = x.choose 2 + ∑ j ∈ S, f j := by
      rw [sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => cut i),sum_add_distrib] at total
      simp at total
      omega
    obtain ⟨b,u,t,v,r⟩ := ih g st sub
    refine ⟨fun l => if l=j then p else b l,u,t,v,fun i => ?_⟩
    rw [sum_insert hj,cut i,r i]
    simp only [if_true]
    have eq : (∑ l ∈ S, if (if l=j then p else b l) = i then f l else 0) =
        ∑ l ∈ S, if b l = i then f l else 0 :=
      sum_congr rfl fun l hl => by rw [if_neg (show l ≠ j from fun e => hj (e ▸ hl))]
    rw [eq]; omega

noncomputable def fee (d : Fin x → ℕ) (j : Fin y) :=
  j.val + ∑ i, if j.val < d i then 0 else 1

lemma sum_fin (x : ℕ) : (∑ j : Fin x, j.val) = x.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j)]
  induction x with
  | zero => rfl
  | succ x ih => rw [sum_range_succ, ih,Nat.choose_succ_succ,Nat.choose_one_right,add_comm]

lemma twice (x : ℕ) : 2*x.choose 2+x = x*x := by
  induction x with
  | zero => rfl
  | succ x ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; nlinarith

lemma row_len (v : ℕ) (h : v ≤ y) :
    (∑ j : Fin y, if j.val < v then 1 else 0 : ℕ) = v := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < v then 1 else 0)]
  rw [← card_filter,show (range y).filter (fun j => j < v) = range v by
    ext j; simp only [mem_filter,mem_range]; omega,card_range]

lemma total_fee (d : Fin x → ℕ) (bd : ∀ i, d i ≤ y) :
    x.choose 2 + (∑ i, d i) + (∑ j : Fin y, fee d j) = (x+y).choose 2 := by
  unfold fee
  rw [sum_add_distrib,sum_fin,sum_comm (s := (univ : Finset (Fin y)))]
  have cut : (∑ i, d i) + (∑ i, ∑ j : Fin y, if j.val < d i then 0 else 1) = x*y := by
    rw [← sum_add_distrib]
    have a (i) : d i + (∑ j : Fin y, if j.val < d i then 0 else 1) = y := by
      conv => lhs; lhs; rw [← row_len _ (bd i)]
      rw [← sum_add_distrib]
      simp [ite_add_ite]
    simpa using sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => a i)
  nlinarith only [cut,twice x,twice y,twice (x+y)]

set_option maxHeartbeats 1400000 in
theorem schedule (hk : 1 ≤ k) (hy : y = 400000*k) (hx : y ≤ x)
    (w : Fin k → ℕ) (total : (∑ i, w i) = (x+y).choose 2) :
    ∃ (a : Fin x → Fin k) (d : Fin x → ℕ) (p : Fin x → Fin k) (b : Fin y → Fin k),
      Monotone d ∧ (∀ j, d j ≤ y) ∧
      ∀ i, w i = part p Fin.val i + part a d i + part b (fee d) i := by
  let Q := 100000*x
  have pos : 0 < Q := by unfold Q; omega
  let I := univ.filter (fun i => w i < Q)
  obtain ⟨a,d,mo,bd,pay⟩ := sorted_rows hk hy hx w I (fun _ h => (mem_filter.mp h).2)
  let v (i) := if i ∈ I then 0 else w i
  have split (i) : w i = v i + part a d i := by
    rw [pay];unfold v;split <;> simp
  have vst (i) : v i = 0 ∨ Q ≤ v i := by
    unfold v
    split
    · exact .inl rfl
    next h => exact .inr (le_of_not_gt fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩))
  have vv : (∑ i, v i) = x.choose 2 + ∑ j : Fin y, fee d j := by
    have h := total_fee d bd
    rw [sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => split i), sum_add_distrib,
      part_total] at total
    omega
  have reserve : k*(Q+(x+y)) < x.choose 2 := by
    unfold Q
    have big := Nat.mul_le_mul_right x (show 400000*k ≤ x by omega)
    have t := Nat.mul_le_mul_left k hx
    have e := Nat.mul_le_mul_right x hk
    nlinarith only [big,t,e,twice x,show 1 ≤ x by omega]
  have high (j : Fin y) : fee d j ≤ x+y := by
    have h : (∑ i, if j.val < d i then 0 else 1 : ℕ) ≤ ∑ _ : Fin x, (1:ℕ) :=
      sum_le_sum fun i _ => by split <;> omega
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
    unfold fee; omega
  obtain ⟨b,u,st,sz,rec⟩ := large_jobs hk (fee d) univ high reserve v vst vv
  let J := univ.filter (fun i => u i ≠ 0)
  have pr (i) : (if i ∈ J then u i else 0) = u i := by
    by_cases h : u i = 0 <;> simp [J,h]
  have e : ∑ i ∈ J, u i = value (range x) := by
    have z : ∑ i ∈ J, u i = ∑ i, u i :=
      sum_subset (subset_univ _) fun i hi no => by_contra fun h => no (mem_filter.mpr ⟨hi,h⟩)
    rw [z,sz,← sum_fin,Fin.sum_univ_eq_sum_range (fun j => j)]
    rfl
  have good : SparseGaps Q (range x) := by
    intro j hj l
    have nil : gaps (range x) j = ∅ := sdiff_eq_empty_iff_subset.mpr
      (range_mono (mem_range.mp hj).le)
    simp [nil] at l
  obtain ⟨p,rule⟩ := divide hk u J (fun _ hj => mem_range.mp hj) le_rfl pos good
    (fun i hi => (st i).resolve_left (mem_filter.mp hi).2) e
  refine ⟨a,d,fun i => p i.val,b,mo,bd,fun i => ?_⟩
  have ans : part (fun j : Fin x => p j.val) Fin.val i = u i := by
    unfold part
    rw [Fin.sum_univ_eq_sum_range (fun j => if p j = i then j else 0), rule,pr]
  rw [ans,split i,rec i]
  unfold part
  omega

end Rainbow.Stairs
