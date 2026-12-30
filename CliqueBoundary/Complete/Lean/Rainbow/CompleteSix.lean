import Rainbow.LinearLower
/-! All fifteen unordered pairs on six poles. -/
noncomputable section
namespace Rainbow.Stairs.Full
open Finset Routes
abbrev W := Fin 6
abbrev E := {p : W × W // p.1 < p.2}
noncomputable def a (e : E) := e.val.1
noncomputable def b (e : E) := e.val.2
abbrev Target := Adj a b

theorem ne (i) : a i ≠ b i := ne_of_lt i.property

theorem simple (i j) (e : (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j)) : i = j := by
  rcases e with h|h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  have u : a i < b i := i.property
  have v : a j < b j := j.property
  rw [h.1,h.2] at u
  exact (lt_asymm u v).elim

theorem full : Complete a b := by
  intro u v e
  rcases lt_or_gt_of_ne e with h|h
  · exact ⟨⟨(u,v),h⟩,.inl rfl,.inr rfl⟩
  exact ⟨⟨(v,u),h⟩,.inr rfl,.inl rfl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem fifteen : Fintype.card E = 15 := by decide

theorem sizes : Fintype.card (W ⊕ E) = 21 ∧ Fintype.card (E × Bool) = 30 := by
  simp [Fintype.card_sum,W,fifteen]

theorem div_val : divisor a b = 31207 := by
  simp [divisor,width,fifteen,W]

theorem exact {k : ℕ} (hk : 31207^2 ≤ k) :
    let m := 31207 * (k/31207^2)
    (∃ w : Fin k → ℕ, (∑ i, w i) = m.choose 2 ∧
      (∃ c : Fin m → Fin m → Fin k, Matches w c) ∧
      ∀ c : Fin m → Fin m → Fin k, Matches w c → Graph.Copy c univ Target) ∧
    (∃ N, IsLeast {p | ∀ n ≥ p, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
      ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬Graph.Copy c univ Target} N ∧
        k < 62414*N ∧ N ≤ 800000*k) := by
  have ok : (divisor a b)^2 ≤ k := by rwa [div_val]
  have low := forced ne ok
  rw [div_val] at low
  obtain ⟨N,least,l,h⟩ := linear ne (complete_obstruction full (by simp [W])) ok
  rw [div_val] at l
  refine ⟨low,N,?_,l,h⟩
  simpa only [Graph.Universal,Matches,and_assoc] using least

end Rainbow.Stairs.Full
