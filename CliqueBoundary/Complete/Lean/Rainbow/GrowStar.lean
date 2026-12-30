import Rainbow.StopCount
/-! Greedy arms with fresh vertices and both colours fresh. The index U
stores the columns still rich to all chosen leaves. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Fans
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S B P W U T : Finset V} {J F : Finset C}
    {m A q L p r : ℕ} {v z : V} {R : V → V → Prop}

inductive Arms (c : V → V → C) (v z : V) (T W : Finset V)
    (R : V → V → Prop) (U₀ : Finset V) :
    ℕ → Finset V → Finset C → Finset V → Prop
  | start : Arms c v z T W R U₀ 0 {v,z} ∅ U₀
  | step {j y P F U i} (prev : Arms c v z T W R U₀ i P F U)
      (row : y ∈ T) (col : j ∈ W)
      (leaf : y ∉ P) (mid : j ∉ P) (ne : j ≠ y)
      (one : c v j ∉ F) (two : c y j ∉ F) (dif : c v j ≠ c y j) :
      Arms c v z T W R U₀ (i+1) (insert y (insert j P))
        (insert (c v j) (insert (c y j) F)) (sel U (R y))

lemma counts {U₀ : Finset V} (st : Arms c v z T W R U₀ r P F U) :
    P.card ≤ 2+2*r ∧ F.card ≤ 2*r ∧ U ⊆ U₀ := by
  induction st with
  | start => exact ⟨(card_insert_le ..).trans (by simp),by simp,Subset.rfl⟩
  | @step j y P F U i _ _ _ leaf mid _ one two _ ih =>
    have a := card_insert_le y (insert j P)
    have b := card_insert_le j P
    have e := card_insert_le (c v j) (insert (c y j) F)
    have f := card_insert_le (c y j) F
    exact ⟨by omega,by omega,fun _ h => ih.2.2 (mem_sel.mp h).1⟩

def Fails (c : V → V → C) (v z : V) (T W : Finset V)
    (R : V → V → Prop) (U₀ : Finset V) (r p : ℕ) :=
  ∀ P F U, Arms c v z T W R U₀ r P F U → U₀.card ≤ p^r*U.card → False

theorem stop {U₀ : Finset V} (fail : Fails c v z T W R U₀ r p)
    (room : 2+2*r ≤ q) :
    ∃ P F U, P.card ≤ q ∧ F.card ≤ q ∧ U ⊆ U₀ ∧ (0 < U₀.card → 0 < U.card) ∧
      ∀ y ∈ T, U.card ≤ p*count U (R y) → Blocked c v W P F y := by
  let live (i : ℕ) := ∃ P F U, Arms c v z T W R U₀ i P F U ∧ U₀.card ≤ p^i*U.card
  let I := sel (range (r+1)) live
  have ne : I.Nonempty := ⟨0,mem_sel.mpr ⟨mem_range.mpr (by omega),_,_,_,.start,by simp⟩⟩
  let i := I.max' ne
  obtain ⟨hi,P,F,U,old,sz⟩ := mem_sel.mp (I.max'_mem ne)
  have lt : i < r := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) (fun e => by
    change Arms c v z T W R U₀ i P F U at old
    change U₀.card ≤ p^i*U.card at sz
    rw [e] at old sz;exact fail _ _ _ old sz)
  have card := counts old
  change P.card ≤ 2+2*i ∧ F.card ≤ 2*i ∧ U ⊆ U₀ at card
  refine ⟨P,F,U,by omega,by omega,card.2.2,?_,?_⟩
  · intro h
    exact Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at sz; omega
  intro y hy l leaf j hj mid diff one two
  by_contra col
  have yes : i+1 ∈ I := by
    refine mem_sel.mpr ⟨mem_range.mpr (by omega),_,_,_,
      .step old hy hj leaf mid diff one two col,?_⟩
    rw [pow_succ,mul_assoc]
    exact sz.trans (Nat.mul_le_mul_left _ l)
  exact Nat.not_succ_le_self i (I.le_max' _ yes)

theorem freeze (r q : ℕ) (z : V) (room : 2+2*r ≤ q)
    (no : ∀ P F U, ¬Arms c v z T W (fun _ _ => True) ∅ r P F U) :
    ∃ P F, P.card ≤ q ∧ F.card ≤ q ∧ ∀ y ∈ T, Blocked c v W P F y := by
  obtain ⟨P,F,U,ps,fs,sub,_,b⟩ :=
    stop (p := 1) (T := T) (W := W) (v := v) (z := z) (R := fun _ _ => True) (U₀ := ∅)
      (fun _ _ _ st _ => no _ _ _ st) room
  have e := subset_empty.mp sub
  exact ⟨P,F,ps,fs,fun y hy => b y hy (by simp [e])⟩

lemma cluster_rows (H : Window c S J m A) (vs : v ∈ S) (ts : T ⊆ S)
    (sub : W ⊆ nbr c S J v) (wide : 2*L*(q+q*m+1) ≤ W.card)
    (room : 2+2*r ≤ q)
    (no : ∀ P F U, ¬Arms c v z T W (fun _ _ => True) ∅ r P F U) :
    ∃ Y ⊆ T, (∀ y ∈ Y, L * count W (mismatch c v y) ≤ W.card) ∧
      T.card*W.card ≤ Y.card*W.card + q*W.card + 4*L*q*A := by
  obtain ⟨_,_,ps,fs,t⟩ := freeze r q z room no
  obtain ⟨Y,yt,_,ok,loss⟩ := near_rows H vs ts ps fs sub wide t
  exact ⟨Y,yt,ok,loss⟩

end Rainbow.Fans
