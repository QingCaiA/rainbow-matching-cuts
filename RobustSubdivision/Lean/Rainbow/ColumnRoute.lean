import Rainbow.ColumnMatch

/-! A numerical sufficient condition for the two possible orientations. -/
noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Rainbow.Diamond
open Routes Book Routes.Port
open scoped Classical
variable {V C R : Type*} [DecidableEq R] [DecidableEq C] [Fintype C]
   {c : V → V → C} {θ : C} {T U : Finset R} {z : Bool → V} {p m : R → V} {l : R → C}
   {B : Finset C} {d : ℕ}

theorem from_columns (liveB : θ ∉ B) {e : Bool} (zi : Function.Injective z) (sym : ∀ x y, c x y = c y x)
    (dp : 1 ≤ d) (enough : 10^8*d ≤ T.card)
    (dx : ∀ v, count T (fun t => p t = v) ≤ d)
    (dy : ∀ v, count T (fun t => m t = v) ≤ d)
    (live : ∀ r ∈ T, Ready c z (p r) ∧ Away z (m r) ∧ m r ≠ p r ∧
      c (p r) (m r) ∈ B ∧ l r ∉ B)
    (marked : ∀ i, count T (fun t => c (p t) (m t) = i) ≤ d)
    (labels : ∀ i, count T (fun t => l t = i) ≤ d)
    (tiny : ∀ r ∈ T, count T (fun t => c (p r) (p t) ∈ B) ≤ d)
    (massive : ∀ i, mass (fun r t => c (p r) (p t)) T {i} ≤ 2*(d*d))
    (own : ∀ r ∈ T, count T (fun t => c (p r) (p t) = l r) ≤ d)
    (left : ∀ r ∈ T, count T (fun t => c (p r) (m t) ≠ l (if e then t else r)) ≤ d)
    (right : ∀ r ∈ T, count T (fun t => c (p t) (m r) ≠ l (if e then r else t)) ≤ d) :
    Safe c θ := by
  let Bad (r t : R) := p t = p r ∨ p t = m r ∨ m t = p r ∨ m t = m r ∨
    c (p t) (m t) = c (p r) (m r) ∨ c (p r) (p t) ∈ B ∨
    c (p r) (m t) ≠ l (if e then t else r) ∨ c (p t) (m r) ≠ l (if e then r else t)
  have rev (r t : R) (h : Bad r t) : Bad t r := by
    unfold Bad at *
    rw [sym (p t) (p r)]
    rcases h with h|h|h|h|h|h|h|h
    · exact .inl h.symm
    · exact .inr (.inr (.inl h.symm))
    · exact .inr (.inl h.symm)
    · exact .inr (.inr (.inr (.inl h.symm)))
    · exact .inr (.inr (.inr (.inr (.inl h.symm))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  have bd (r) (hr : r ∈ T) : count T (Bad r) ≤ 8*d :=
    (unions (dx _) (unions (dx _) (unions (dy _) (unions (dy _) (unions (marked _)
      (unions (tiny _ hr) (unions (left _ hr) (right _ hr)))))))).trans (by omega)
  have sub : d ≤ 80*d := by omega
  apply leaf_cycle (p := p) (m := m) (l := l) (s := 80*d) (z := z) (B := B)
    liveB zi sym rev bd (fun i => (massive i).trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul sub sub)))
    (fun i => (labels i).trans sub) _ (by omega) (by unfold Shielded.cost; omega)
    (by omega) live
  · intro r hr t ht _ h
    simp only [Bad,not_or] at h
    exact ⟨Ne.symm h.1, Ne.symm h.2.2.2.1, Ne.symm h.2.1,
      Ne.symm h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  · refine ⟨e,?_⟩
    intro r hr t ht _ h
    simp only [Bad,not_or,ne_eq,not_not] at h
    exact h.2.2.2.2.2.2.2
  intro r hr
  apply le_trans _ ((own r hr).trans sub)
  exact card_le_card fun _ h => mem_sel.mpr
    ⟨(mem_nbr.mp h).1,mem_singleton.mp (mem_nbr.mp h).2.2⟩

set_option maxHeartbeats 1000000 in
theorem route_switch (liveB : θ ∉ B) (zi : Function.Injective z) (sym : ∀ x y, c x y = c y x)
    (dp : 1 ≤ d) (enough : 10^12*d ≤ T.card)
    (dx : ∀ v, count T (fun t => p t = v) ≤ d)
    (dy : ∀ v, count T (fun t => m t = v) ≤ d)
    (px : ∀ r ∈ T, Ready c z (p r) ∧ Away z (m r) ∧ p r ≠ m r ∧ c (p r) (m r) ∈ B)
    (marked : ∀ i, count T (fun t => c (p t) (m t) = i) ≤ d)
    (tiny : ∀ r ∈ T, count T (fun t => c (p r) (p t) ∈ B) ≤ d)
    (cross : ∀ r ∈ T, count T (fun t => c (p r) (m t) ∈ B) ≤ d)
    (massive : ∀ i, mass (fun r t => c (p r) (p t)) T {i} ≤ 2*(d*d))
    (long : ∀ r ∈ T, count T (fun t => Rich c 50 (p r) (p t)) ≤ d)
    (spread : ∀ r ∈ T, ∀ i, count T (fun t => c (p r) (m t) = i) ≤ d)
    (pass : ∀ l : R → C, (∃ v, ∀ r, l r = c v (m r)) → ∃ H ⊆ T, 4*H.card ≤ T.card ∧ ∀ r ∈ T, r ∉ H →
      count T (fun t => c (p r) (p t) = l r) ≤ d ∨
      (Ready c z (m r) ∧ count T (fun t => c (m r) (m t) = l r) ≤ d ∧
        count T (fun t => c (m r) (m t) ∈ B) ≤ d ∧
        ∀ i, mass (fun r t => c (m r) (m t)) T {i} ≤ 2*(d*d))) :
    Safe c θ := by
  obtain ⟨l,base,U,ut,large,fib,out,row,col⟩ := align (S := T.image p ∪ T.image m)
    (fun _ h => mem_union_left _ (mem_image_of_mem _ h))
    (fun _ h => mem_union_right _ (mem_image_of_mem _ h)) (by omega) dp long dy spread cross
  obtain ⟨H,_,cheap,good⟩ := pass l base
  let A := U \ H
  have au : A ⊆ U := sdiff_subset
  have at' : A ⊆ T := au.trans ut
  have sz : U.card ≤ A.card + H.card := card_le_card_sdiff_add_card
  let left (r) := count T (fun t => c (p r) (p t) = l r) ≤ d
  let X := sel A left
  let Y := A \ X
  have xt : X ⊆ A := fun _ h => (mem_sel.mp h).1
  have yt : Y ⊆ A := sdiff_subset
  have split : A.card ≤ Y.card + X.card := card_le_card_sdiff_add_card
  have dd : d ≤ 1200*d := by omega
  have trans {X : Finset R} (xu : X ⊆ A) {f : R → Prop} (u : count T f ≤ d) :
      count X f ≤ 1200*d := (csub (xu.trans at') (fun _ _ a => a)).trans (u.trans dd)
  by_cases big : 10^8*(1200*d) ≤ X.card
  · have v := xt.trans at'
    refine from_columns (e := true) (z := z) (B := B) (l := l) (m := m) (p := p)
      liveB zi sym (by omega : 1 ≤ 1200*d) big (fun i => trans xt (dx i)) (fun i => trans xt (dy i))
      (fun r h => ⟨(px r (v h)).1,(px r (v h)).2.1,(px r (v h)).2.2.1.symm,(px r (v h)).2.2.2,
        out r (au (xt h))⟩) (fun i => trans xt (marked i)) (fun i => trans xt (fib i))
      (fun r h => trans xt (tiny r (v h)))
      (fun i => (mass_mono v Subset.rfl).trans ((massive i).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul dd dd))))
      (fun _ h => trans xt (mem_sel.mp h).2) (fun r h => ?_) (fun r h => ?_)
    · exact (csub v (fun _ _ a => a)).trans (row r (au (xt h)))
    exact (csub (xt.trans au) (fun _ _ a => a)).trans (col r (au (xt h)))
  have v := yt.trans at'
  have yes (r) (hr : r ∈ Y) := (good r (v hr) (mem_sdiff.mp (yt hr)).2).resolve_left
    (fun h => (mem_sdiff.mp hr).2 (mem_sel.mpr ⟨yt hr,h⟩))
  have big' : 10^8*(1200*d) ≤ Y.card := by omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < Y.card by omega)
  refine from_columns (e := false) (z := z) (B := B) (l := l) (m := p) (p := m)
    liveB zi sym (by omega : 1 ≤ 1200*d) big' (fun i => trans yt (dy i)) (fun i => trans yt (dx i))
    (fun r h => ⟨(yes r h).1,ready_away (px r (v h)).1,(px r (v h)).2.2.1,
      by rw [sym]; exact (px r (v h)).2.2.2,out r (au (yt h))⟩)
    (fun i => ?_) (fun i => trans yt (fib i))
    (fun r h => trans yt (yes r h).2.2.1)
    (fun i => (mass_mono v Subset.rfl).trans (((yes u hu).2.2.2 i).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul dd dd))))
    (fun r h => trans yt (yes r h).2.1) (fun r h => ?_) (fun r h => ?_)
  · exact (csub v (fun _ _ a => (sym _ _).trans a)).trans ((marked i).trans dd)
  · exact (csub (yt.trans au) (fun _ _ a e => a ((sym _ _).trans e))).trans (col r (au (yt h)))
  exact (csub v (fun _ _ a e => a ((sym _ _).trans e))).trans (row r (au (yt h)))

end Rainbow.Diamond
