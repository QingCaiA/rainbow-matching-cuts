import Rainbow.UpperTests
/-! The join of four poles with an independent Fin r. -/
noncomputable section
namespace Rainbow.Fans
open Finset Routes
abbrev K := Fin 4
abbrev Pair := {p : K × K // p.1 < p.2}
abbrev W (r : ℕ) := K ⊕ Fin r
abbrev E (r : ℕ) := Pair ⊕ (K × Fin r)
noncomputable def a (r : ℕ) : E r → W r := Sum.elim (fun p => .inl p.val.1) (fun p => .inl p.1)
noncomputable def b (r : ℕ) : E r → W r := Sum.elim (fun p => .inl p.val.2) (fun p => .inr p.2)
abbrev Target (r : ℕ) := Adj (a r) (b r)

theorem no_loop (r) (i : E r) : a r i ≠ b r i := by
  cases i with
  | inl p => exact fun e => ne_of_lt p.property (Sum.inl.inj e)
  | inr _ => exact Sum.inl_ne_inr

theorem simple (r) (i j : E r) (h : (a r i = a r j ∧ b r i = b r j) ∨
    (a r i = b r j ∧ b r i = a r j)) : i = j := by
  rcases i with u|u <;> rcases j with v|v <;> simp [a,b] at h ⊢
  · rcases h with h|h
    · exact Subtype.ext (Prod.ext h.1 h.2)
    have g := u.property
    rw [h.1,h.2] at g
    exact (lt_asymm v.property g).elim
  exact Prod.ext h.1 h.2

theorem incidence (r) (u v : W r) (ne : u ≠ v) :
    (∃ i, End (a r) (b r) i u ∧ End (a r) (b r) i v) ↔
      (∃ x, u = .inl x) ∨ (∃ x, v = .inl x) := by
  rcases u with u|u <;> rcases v with v|v
  · refine ⟨fun _ => .inl ⟨u,rfl⟩,fun _ => ?_⟩
    rcases lt_or_gt_of_ne (show u ≠ v from fun h => ne (congrArg Sum.inl h)) with h|h
    · exact ⟨.inl ⟨(u,v),h⟩,.inl rfl,.inr rfl⟩
    exact ⟨.inl ⟨(v,u),h⟩,.inr rfl,.inl rfl⟩
  · exact ⟨fun _ => .inl ⟨u,rfl⟩,fun _ => ⟨.inr (u,v),.inl rfl,.inr rfl⟩⟩
  · exact ⟨fun _ => .inr ⟨v,rfl⟩,fun _ => ⟨.inr (v,u),.inr rfl,.inl rfl⟩⟩
  constructor
  · rintro ⟨i,h,g⟩
    have x : (Sum.inr u : W r) = b r i := h.resolve_left (by cases i <;> exact Sum.inr_ne_inl)
    have y : (Sum.inr v : W r) = b r i := g.resolve_left (by cases i <;> exact Sum.inr_ne_inl)
    exact (ne (x.trans y.symm)).elim
  simp

theorem sizes (r) : Fintype.card (W r) = 4+r ∧ Fintype.card (E r) = 6+4*r ∧
    Fintype.card (W r ⊕ E r) = 10+5*r ∧ Fintype.card (E r × Bool) = 12+8*r := by
  have six : Fintype.card Pair = 6 := by decide
  simp [W,E,Fintype.card_sum,K,six]
  omega

theorem upper {r} (pos : 1 ≤ r) : Crown.LogUpper (Target r) := by
  let f : K → W r := .inl
  let u : W r := .inr ⟨0,pos⟩
  let U := insert u (univ.image f)
  apply Crown.five_upper (no_loop r) (U := U)
  · intro x hx y hy e
    apply (incidence r _ _ e).mpr
    rcases mem_insert.mp hx with rfl|m
    · exact .inr (by obtain ⟨v,_,g⟩ := mem_image.mp ((mem_insert.mp hy).resolve_left e.symm)
                     exact ⟨v,g.symm⟩)
    exact .inl (by obtain ⟨v,_,g⟩ := mem_image.mp m
                   exact ⟨v,g.symm⟩)
  have no : u ∉ univ.image f := by simp [u,f]
  rw [show U = insert u (univ.image f) from rfl,card_insert_of_not_mem no,
    card_image_of_injective _ (show Function.Injective f from Sum.inl_injective),card_univ]
  simp [K]

end Rainbow.Fans
