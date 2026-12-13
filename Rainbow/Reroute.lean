import Rainbow.Rich

/-! A bound on witnesses which cannot be replaced when their two
colours are protected from the forbidden list. -/
noncomputable section
namespace Rainbow.Routes
open Finset Book
open scoped Classical

variable {V C : Type*} {c : V → V → C} {S : Finset V} {x y z : V} {h : ℕ}

/-- The supplied vertex may itself be forbidden. Only its colours are protected. -/
def Replaceable (c : V → V → C) (S : Finset V) (h : ℕ) (x y z : V) :=
  ∀ (P : Finset V) (F : Finset C), P.card ≤ h → F.card ≤ h →
    c x z ∉ F → c y z ∉ F →
    ∃ w ∈ S, w ∉ P ∧ x ≠ w ∧ y ≠ w ∧ c x w ≠ c y w ∧ c x w ∉ F ∧ c y w ∉ F

def Fragile (c : V → V → C) (S : Finset V) (h : ℕ) (x y z : V) :=
  x ≠ z ∧ y ≠ z ∧ c x z ≠ c y z ∧ ¬ Replaceable c S h x y z

theorem Replaceable.swap (r : Replaceable c S h x y z) : Replaceable c S h y x z := by
  intro P F p f a b
  obtain ⟨w,m,o,i,j,k,l,r⟩ := r P F p f b a
  exact ⟨w,m,o,j,i,k.symm,r,l⟩

theorem Fragile.swap (r : Fragile c S h x y z) : Fragile c S h y x z :=
  ⟨r.2.1,r.1,r.2.2.1.symm,fun u => r.2.2.2 u.swap⟩

private theorem cover_bad (r : Fragile c S h x y z) :
    ∃ (P : Finset V) (F : Finset C), P.card ≤ h ∧ F.card ≤ h ∧
      c x z ∉ F ∧ c y z ∉ F ∧ ∀ w ∈ S, Fragile c S h x y w →
      w ∈ P ∨ c x w ∈ F ∨ c y w ∈ F := by
  have k := r.2.2.2
  unfold Replaceable at k
  push_neg at k
  obtain ⟨P,F,p,f,a,b,hit⟩ := k
  refine ⟨P,F,p,f,a,b,fun w hw d => ?_⟩
  by_contra! no
  exact no.2.2 (hit w hw no.1 d.1 d.2.1 d.2.2.1 no.2.1)

private lemma one_pair (i j : C) :
    count S (fun w => Fragile c S h x y w ∧ c x w = i ∧ c y w = j) ≤ h := by
  unfold count
  generalize eq : sel S _ = X
  rcases X.eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp [e]
  have read (w) (hw : w ∈ X) := mem_sel.mp (eq.symm ▸ hw : w ∈ sel S
    (fun w => Fragile c S h x y w ∧ c x w = i ∧ c y w = j))
  obtain ⟨_,d,rfl,rfl⟩ := read z hz
  obtain ⟨P,F,p,_,a,b,hit⟩ := cover_bad d
  apply le_trans _ p
  refine card_le_card fun w hw => ?_
  obtain ⟨sw,dw,u,v⟩ := read w hw
  exact (hit w sw dw).resolve_right (fun t => (t.imp (u ▸ ·) (v ▸ ·)).elim a b)

private lemma one_end (i : C) :
    count S (fun w => Fragile c S h x y w ∧ c x w = i) ≤ h + h*h := by
  let X := sel S (fun w => Fragile c S h x y w ∧ c x w = i)
  change X.card ≤ _
  rcases X.eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp [e]
  have read (w) (hw : w ∈ X) := mem_sel.mp hw
  obtain ⟨_,d,rfl⟩ := read z hz
  obtain ⟨P,F,p,f,a,_,hit⟩ := cover_bad d
  let Y (j : C) := sel S (fun w => Fragile c S h x y w ∧ c x w = c x z ∧ c y w = j)
  have sub : X ⊆ P ∪ F.biUnion Y := by
    intro w hw
    obtain ⟨sw,dw,u⟩ := read w hw
    rcases hit w sw dw with e|e|e
    · exact mem_union_left _ e
    · exact (a (u ▸ e)).elim
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,e,mem_sel.mpr ⟨sw,dw,u,rfl⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add p
    (card_biUnion_le.trans ((times F h fun j _ => one_pair _ j).trans (Nat.mul_le_mul_right h f)))))

noncomputable def risk (h : ℕ) := h + 2*(h*(h+h*h))

/-- Uniform in the host and the palette. No symmetry or colour bound is required. -/
theorem fragile_count (c : V → V → C) (S : Finset V) (h : ℕ) (x y : V) :
    count S (Fragile c S h x y) ≤ risk h := by
  let X := sel S (Fragile c S h x y)
  change X.card ≤ _
  rcases X.eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp [e]
  obtain ⟨P,F,p,f,_,_,hit⟩ := cover_bad (mem_sel.mp hz).2
  let L (u v : V) (i : C) := sel S (fun w => Fragile c S h u v w ∧ c u w = i)
  have size (u v : V) : (F.biUnion (L u v)).card ≤ h*(h+h*h) :=
    card_biUnion_le.trans ((times F _ fun i _ => one_end i).trans (Nat.mul_le_mul_right _ f))
  have sub : X ⊆ P ∪ (F.biUnion (L x y) ∪ F.biUnion (L y x)) := by
    intro w hw
    obtain ⟨sw,dw⟩ := mem_sel.mp hw
    rcases hit w sw dw with e|e|e
    · exact mem_union_left _ e
    · exact mem_union_right _ (mem_union_left _
        (mem_biUnion.mpr ⟨_,e,mem_sel.mpr ⟨sw,dw,rfl⟩⟩))
    exact mem_union_right _ (mem_union_right _
      (mem_biUnion.mpr ⟨_,e,mem_sel.mpr ⟨sw,dw.swap,rfl⟩⟩))
  unfold risk
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add p
    ((card_union_le ..).trans (Nat.add_le_add (size _ _) (size _ _)))))

end Rainbow.Routes
