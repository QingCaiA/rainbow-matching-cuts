import Rainbow.GrowStar
/-! A deterministic replacement for the constant-size random sample:
maximize the open part of a row, then compare with all blocked leaves. -/
noncomputable section
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Fans
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {c : V → V → C} {S B G U : Finset V} {q A s : ℕ} {v : V}
  {P : V → Finset V} {F : V → Finset C}

def liveAt (c : V → V → C) (G : Finset V) (P : V → Finset V)
    (F : V → Finset C) (v : V) := sel G (fun j => j ∉ P v ∧ c v j ∉ F v)

lemma both_sides (bs : B ⊆ S) (sym : ∀ x y, c x y = c y x)
    (top : ∀ i, mass c S {i} ≤ 2*A) (sq : A ≤ s*s)
    (D : V → Finset C) (short : ∀ x ∈ B, (D x).card ≤ q)
    (R : V → V → Prop)
    (hit : ∀ y ∈ B, ∀ j ∈ B, ¬R y j → ¬R j y → y ≠ j ∧ c y j ∈ D y) :
    B.card^2 ≤ 3*B.card*q*s+2*(∑ y ∈ B,count B (R y)) := by
  let E (y j) := y ≠ j ∧ c y j ∈ (univ : Finset C) ∧ c y j ∈ D y ∧ c y j ∈ D j
  have a : (∑ y ∈ B,count B (E y)) ≤ 3*B.card*q*s := both bs D (fun i _ => top i) short sq
  have line (y) (hy : y ∈ B) :
      B.card ≤ count B (E y) + (count B (R y) + count B (fun j => R j y)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro j hj
    by_cases l : R y j
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨hj,l⟩))
    by_cases r : R j y
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨hj,r⟩))
    obtain ⟨ne,h⟩ := hit y hy j hj l r
    have z := (hit j hj y hy r l).2
    rw [sym j y] at z
    exact mem_union_left _ (mem_sel.mpr ⟨hj,ne,mem_univ _,h,z⟩)
  have e := below B _ line
  rw [sum_add_distrib,sum_add_distrib,← swap_count B B R] at e
  linarith only [e,a]

lemma level_limit (us : U ⊆ S) (bs : B ⊆ S)
    (top : ∀ i, mass c S {i} ≤ 2*A) (v : V) (L : Finset C) :
    B.card*count U (fun j => c v j ∈ L) ≤
      (∑ y ∈ B,count U (mismatch c v y)) + L.card*(2*A) := by
  have eq (y) (_hy : y ∈ B) :
      count U (fun j => c v j ∈ L) ≤ count U (mismatch c v y)+(nbr c S L y).card := by
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro j hj
    obtain ⟨ju,h⟩ := mem_sel.mp hj
    by_cases b : mismatch c v y j
    · exact mem_union_left _ (mem_sel.mpr ⟨ju,b⟩)
    unfold mismatch at b
    push_neg at b
    exact mem_union_right _ (mem_nbr.mpr ⟨us ju,b.1,b.2 ▸ h⟩)
  have z := below B _ eq
  rw [sum_add_distrib] at z
  exact z.trans (Nat.add_le_add_left ((total_rows Subset.rfl bs L).trans
    (mass_bound c S L A (fun i _ => top i))) _)

set_option maxHeartbeats 1400000 in
theorem open_limit (sym : ∀ x y, c x y = c y x)
    (top : ∀ i, mass c S {i} ≤ 2*A) (sq : A ≤ s*s)
    (gs : G ⊆ S) (bg : B ⊆ G)
    (ps : ∀ y ∈ G, (P y).card ≤ q) (fs : ∀ y ∈ G, (F y).card ≤ q)
    (vg : v ∈ G) (mx : ∀ y ∈ B, (liveAt c G P F y).card ≤ (liveAt c G P F v).card)
    (stop : ∀ y ∈ B, y ∉ P v ∧ Blocked c v G (P v) (F v) y)
    (same : B ⊆ liveAt c G P F v ∨ Disjoint B (liveAt c G P F v)) :
    B.card^2 ≤ 3*B.card*(q+1)*s + 20*(q+1)*(A+B.card) := by
  let U := liveAt c G P F v
  have us : U ⊆ S := fun _ h => gs (mem_sel.mp h).1
  have bs := bg.trans gs
  let E (y) := count U (mismatch c v y)
  have err : (∑ y ∈ B,E y) ≤ B.card + q*(2*A) := by
    have row (y) (hy : y ∈ B) : E y ≤ 1+(nbr c S (F v) y).card := by
      apply le_trans _ (Nat.add_le_add_right (card_singleton y).le _)
      apply le_trans _ (card_union_le ..)
      apply card_le_card
      intro j hj
      obtain ⟨ju,e⟩ := mem_sel.mp hj
      obtain ⟨jg,free,col⟩ := mem_sel.mp ju
      by_cases h : j = y
      · exact mem_union_left _ (mem_singleton.mpr h)
      refine mem_union_right _ (mem_nbr.mpr ⟨gs jg,Ne.symm h,?_⟩)
      obtain ⟨p,t⟩ := stop y hy
      exact by_contra fun n => e.elim (Ne.symm h) (fun l => l (t p j jg free h col n))
    have e := sum_le_sum row
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at e
    exact e.trans (Nat.add_le_add_left ((total_rows Subset.rfl bs _).trans
      ((mass_bound c S _ A (fun i _ => top i)).trans (Nat.mul_le_mul_right _ (fs v vg)))) _)
  rcases same with side|side
  · have t := both_sides bs sym top sq (fun y => {c v y})
      (q := 1) (by simp) (mismatch c v) (by
        intro y _ j _ a b
        unfold mismatch at a b
        push_neg at a b
        exact ⟨a.1,mem_singleton.mpr ((sym y j).trans b.2.symm)⟩)
    have lt : (∑ y ∈ B,count B (mismatch c v y)) ≤ ∑ y ∈ B,E y :=
      sum_le_sum fun _ _ => card_le_card fun _ h =>
        mem_sel.mpr ⟨side (mem_sel.mp h).1,(mem_sel.mp h).2⟩
    linarith only [t,lt,err,Nat.zero_le (q*B.card*s),Nat.zero_le (q*A),Nat.zero_le A,
      Nat.zero_le (q*B.card),Nat.zero_le B.card]
  let cost (y) := count U (fun j => c v j ∈ F y)
  have extra : (∑ y ∈ B,cost y) ≤ B.card + 4*q*A := by
    rcases B.eq_empty_or_nonempty with h|h
    · simp [h]
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr h)
    rw [mul_sum]
    exact times B _ fun y hy => by
      apply (level_limit us bs top v (F y)).trans
      exact (Nat.add_le_add err (Nat.mul_le_mul_right _ (fs y (bg hy)))).trans (by
        ring_nf; exact le_rfl)
  let R (y j) := y = j ∨ j ∈ P y ∨ j ∈ liveAt c G P F y
  have line (y) (hy : y ∈ B) : count B (R y) ≤ 1+q+(q+(E y+cost y)) := by
    let X := liveAt c G P F y
    have spill : (X \ U).card ≤ (U \ X).card := by
      have m : X.card ≤ U.card := mx y hy
      have h := card_sdiff_add_card X U
      have t := card_sdiff_add_card U X
      rw [union_comm] at t
      omega
    have lose : U \ X ⊆ P y ∪ (sel U (mismatch c v y) ∪ sel U (fun j => c v j ∈ F y)) := by
      intro j hj
      obtain ⟨ju,out⟩ := mem_sdiff.mp hj
      by_cases p : j ∈ P y
      · exact mem_union_left _ p
      apply mem_union_right
      by_cases h : mismatch c v y j
      · exact mem_union_left _ (mem_sel.mpr ⟨ju,h⟩)
      have z : c v j = c y j := by_contra fun b => h (.inr b)
      exact mem_union_right _ (mem_sel.mpr ⟨ju,by
        rw [z];exact by_contra fun b => out (mem_sel.mpr ⟨(mem_sel.mp ju).1,p,b⟩)⟩)
    have cov : sel B (R y) ⊆ (P y ∪ {y}) ∪ (X \ U) := by
      intro j hj
      obtain ⟨jb,h⟩ := mem_sel.mp hj
      rcases h with a|a|a
      · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr a.symm))
      · exact mem_union_left _ (mem_union_left _ a)
      exact mem_union_right _ (mem_sdiff.mpr ⟨a,disjoint_left.mp side jb⟩)
    exact (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (by rw [card_singleton,add_comm];exact Nat.add_le_add_left (ps y (bg hy)) 1))
      (spill.trans ((card_le_card lose).trans ((card_union_le ..).trans
        (Nat.add_le_add (ps y (bg hy)) (card_union_le ..)))))))
  have t := both_sides bs sym top sq F (fun y h => fs y (bg h)) R (by
    intro y _ j hj no _
    unfold R at no
    push_neg at no
    exact ⟨no.1,by_contra fun g => no.2.2 (mem_sel.mpr ⟨bg hj,no.2.1,g⟩)⟩)
  have bound := sum_le_sum line
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at bound
  linarith only [t,bound,err,extra,Nat.zero_le (B.card*s),Nat.zero_le B.card,
    Nat.zero_le (q*A),Nat.zero_le (q*B.card),Nat.zero_le A]

end Rainbow.Fans
