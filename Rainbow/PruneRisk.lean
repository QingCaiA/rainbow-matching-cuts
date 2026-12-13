import Rainbow.Reroute

/-! Remove centres with many vertices of high incompatibility degree.
The remaining loss at a good centre is at most b vertices. -/
noncomputable section
namespace Rainbow.Routes
open Book Finset
open scoped Classical
variable {V C : Type*} {S : Finset V} {b : ℕ} {c : V → V → C}

def clash (c : V → V → C) (S : Finset V) (h : ℕ) (z x y : V) :=
  Fragile c S h x y z

theorem aggregate (c : V → V → C) (S : Finset V) (h : ℕ) :
    (∑ z ∈ S, ∑ x ∈ S, count S (clash c S h z x)) ≤ risk h * S.card^2 := by
  rw [sum_comm]
  calc
    _ ≤ S.card * (S.card * risk h) := by
      refine times S _ fun x _ => ?_
      rw [swap_count S S (fun z y => clash c S h z x y)]
      exact times S _ fun y _ => fragile_count c S h x y
    _ = _ := by ring

noncomputable def spoiled (c : V → V → C) (S : Finset V) (h b : ℕ) (z : V) :=
  sel S (fun x => b < count S (clash c S h z x))

theorem thin_centres [DecidableEq V] (c : V → V → C) (S : Finset V) (h b : ℕ) (pos : 1 ≤ b)
    (space : S.card^3 ≤ b^4) :
    ∃ U ⊆ S, (S \ U).card * S.card ≤ risk h * b^2 ∧
      ∀ z ∈ U, (spoiled c S h b z).card ≤ b := by
  let U := sel S fun z => (spoiled c S h b z).card ≤ b
  have sub : U ⊆ S := fun _ e => (mem_sel.mp e).1
  refine ⟨U,sub,?_,fun _ e => (mem_sel.mp e).2⟩
  have low : (S \ U).card * b^2 ≤ risk h * S.card^2 := by
    apply le_trans _ (aggregate c S h)
    apply le_trans _ (sum_le_sum_of_subset (sdiff_subset : S \ U ⊆ S))
    apply below
    intro z hz
    have big : b ≤ (spoiled c S h b z).card :=
      (lt_of_not_ge (fun e => (mem_sdiff.mp hz).2 (mem_sel.mpr ⟨(mem_sdiff.mp hz).1,e⟩))).le
    have sb : spoiled c S h b z ⊆ S := fun _ e => (mem_sel.mp e).1
    rw [sq]
    apply le_trans (Nat.mul_le_mul_right b big)
    apply le_trans _ (sum_le_sum_of_subset sb)
    exact below _ _ fun _ e => (mem_sel.mp e).2.le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
  linarith only [Nat.mul_le_mul_right S.card low,Nat.mul_le_mul_left (risk h) space]

end Rainbow.Routes
