import Rainbow.GrowStar
/-! Bounds for exceptional vertices. There is no dyadic degree summation
in the weighted estimate. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Rainbow.Fans
open Finset Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S B P W U T Y : Finset V} {J F : Finset C} {m A q L r M : ℕ}
  {v z : V} {R : V → V → Prop}

def sizeAt (c : V → V → C) (S : Finset V) (J : Finset C) (v : V) := (nbr c S J v).card

def cutRows (T : Finset V) (d : V → ℕ) (v : V) := sel T (fun u => d u ≤ d v)
def cutCols (T W : Finset V) (d : V → ℕ) (R : V → V → Prop) (L : ℕ) (v : V) :=
  sel W (active T R d L v)

/-- For the centre v, the leaves can only use rows of degree at most d(v).
The initial columns all meet a large amount of this restricted weight. -/
def Stops (c : V → V → C) (S T W : Finset V) (J : Finset C)
    (R : V → V → Prop) (z : V) (r L : ℕ) :=
  let d := sizeAt c S J
  ∀ v ∈ T, W.card ≤ 2*L*(cutCols T W d R L v).card →
    Fails c v z (cutRows T d v) (nbr c S J v) R (cutCols T W d R L v) r (4*L)

lemma many_blocked (wp : 0 < W.card) (room : 2+2*r ≤ q)
    (dense : ∀ v ∈ T, W.card ≤ L*count W (R v))
    (non : 0 < ∑ v ∈ T, sizeAt c S J v)
    (fail : Stops c S T W J R z r L) :
    let d := sizeAt c S J
    ∃ v ∈ T, ∃ B ⊆ T, ∃ P F, P.card ≤ q ∧ F.card ≤ q ∧
      (∀ u ∈ B, Blocked c v (nbr c S J v) P F u) ∧
      (∑ u ∈ T,d u) ≤ 4*L*(∑ u ∈ B,d u) ∧ (∀ u ∈ B,d u ≤ d v) := by
  let d := sizeAt c S J
  obtain ⟨v,hv,big⟩ := pivot non dense
  obtain ⟨P,F,U,ps,fs,sub,live,rule⟩ := stop (fail v hv big) room
  have pos : 0 < (cutCols T W d R L v).card := by
    exact Nat.pos_of_ne_zero fun e => by
      change W.card ≤ 2*L*(cutCols T W d R L v).card at big
      rw [e,mul_zero] at big
      omega
  let B := sel (cutRows T d v) (Blocked c v (nbr c S J v) P F)
  have b (u) (hu : u ∈ B) : u ∈ T ∧ d u ≤ d v := mem_sel.mp (mem_sel.mp hu).1
  refine ⟨v,hv,B,fun _ h => (b _ h).1,P,F,ps,fs,fun _ h => (mem_sel.mp h).2,?_,
    fun _ h => (b _ h).2⟩
  refine stuck_load (T := T) (d := d) (v := v) (C := L) (R := R) (live pos)
    (fun _ h => (mem_sel.mp (sub h)).2) ?_
  intro u hu lo high
  have row : u ∈ cutRows T d v := mem_sel.mpr ⟨hu,lo⟩
  exact mem_sel.mpr ⟨row,rule u row high⟩

variable (H : Window c S J m A)
include H

theorem max_degree (vs : v ∈ S) (ys : Y ⊆ S) (room : 2+2*r ≤ q)
    (thick : 4*(q+1+m) ≤ Y.card)
    (no : ∀ P F U, ¬Arms c v z Y (nbr c S J v) (fun _ _ => True) ∅ r P F U) :
    sizeAt c S J v ≤ 2*(q+q*m) ∨ Y.card * sizeAt c S J v ≤ 8*q*A := by
  obtain ⟨P,F,ps,fs,fail⟩ := freeze r q z room no
  by_cases h : 2*(q+q*m) ≤ sizeAt c S J v
  · have t := rectangle H vs ys ps fs Subset.rfl h fail
    unfold sizeAt at *
    exact .inr (by linarith only [t,Nat.mul_le_mul_right (nbr c S J v).card thick])
  exact .inl (le_of_not_ge h)

set_option maxHeartbeats 900000 in
theorem weighted_mass (sub : T ⊆ S) (wp : 0 < W.card) (room : 2+2*r ≤ q)
    (dense : ∀ v ∈ T, W.card ≤ L*count W (R v))
    (high : ∀ v ∈ T, 2*(q+q*m) ≤ sizeAt c S J v)
    (stop' : Stops c S T W J R z r L) (peak : ∀ v ∈ T, sizeAt c S J v ≤ M) :
    (∑ u ∈ T, sizeAt c S J u) ≤ 4*L*(2*(q+1+m)*M+4*q*A) := by
  by_cases non : 0 < ∑ u ∈ T, sizeAt c S J u
  · obtain ⟨v,hv,B,bt,P,F,ps,fs,bad,load,small⟩ := many_blocked wp room dense non stop'
    apply load.trans
    apply Nat.mul_le_mul_left
    apply (times B _ small).trans
    exact (rectangle H (sub hv) (bt.trans sub) ps fs Subset.rfl (high v hv) bad).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (peak _ hv)) _)
  exact (Nat.eq_zero_of_not_pos non).le.trans (Nat.zero_le _)

/-- The degree tail follows by taking unit weights. -/
theorem degree_tail (sub : T ⊆ S) (wp : 0 < W.card) (room : 2+2*r ≤ q)
    (dense : ∀ v ∈ T, W.card ≤ L*count W (R v))
    (low : ∀ v ∈ T, M ≤ sizeAt c S J v) (large : 2*(q+q*m) ≤ M) (mp : 1 ≤ M)
    (fail : ∀ v ∈ T, W.card ≤ 2*L*(cutCols T W (fun _ => 1) R L v).card →
      Fails c v z T (nbr c S J v) R (cutCols T W (fun _ => 1) R L v) r (4*L)) :
    T.card*M ≤ 4*L*(2*(q+1+m)*M+4*q*A) := by
  rcases T.eq_empty_or_nonempty with h|h
  · simp [h]
  have a : 0 < ∑ _ ∈ T, (1:ℕ) := by simpa using card_pos.mpr h
  obtain ⟨v,hv,big⟩ := pivot a dense
  obtain ⟨P,F,U,ps,fs,cut,live,rule⟩ := stop (fail v hv big) room
  have pos : 0 < (cutCols T W (fun _ => 1) R L v).card := by
    exact Nat.pos_of_ne_zero fun e => by
      change W.card ≤ 2*L*(cutCols T W (fun _ => 1) R L v).card at big
      rw [e,mul_zero] at big;omega
  let B := sel T (Blocked c v (nbr c S J v) P F)
  have t := stuck_load (T := T) (d := fun _ => 1) (v := v) (C := L) (R := R) (B := B) (live pos)
    (fun _ h => (mem_sel.mp (cut h)).2) (fun u h _ g => mem_sel.mpr ⟨h,rule u h g⟩)
  simp only [sum_const,smul_eq_mul,mul_one] at t
  have high := low v hv
  have bs : B ⊆ S := fun _ h => sub (mem_sel.mp h).1
  have g := rectangle H (sub hv) bs ps fs Subset.rfl (large.trans high)
    (fun _ h => (mem_sel.mp h).2)
  have e : B.card*M ≤ 2*(q+1+m)*M+4*q*A := by
    apply Nat.le_of_mul_le_mul_right _ (mp.trans high)
    unfold sizeAt at high ⊢
    linarith only [Nat.mul_le_mul_right M g, Nat.mul_le_mul_left (4*q*A) high]
  linarith only [Nat.mul_le_mul_right M t,Nat.mul_le_mul_left (4*L) e]

end Rainbow.Fans
