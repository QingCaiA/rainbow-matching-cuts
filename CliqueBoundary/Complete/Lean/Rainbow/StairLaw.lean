import Rainbow.Matrix
/-! Two possible colours at the first end on X, one on Y. -/
noncomputable section
namespace Rainbow.Stairs
open Finset
variable {x y k n : ℕ} {V C : Type*}

noncomputable def limit : Bool → ℕ := fun b => if b then 2 else 1
def Controlled (c : V → V → C) :=
  ∃ (s : V → Bool) (r : V → ℕ) (P : V → Finset C),
    (∀ u, (P u).card ≤ limit (s u)) ∧
    ∀ u v, s u = s v → r v ≤ r u → ∀ z, c u z ≠ c v z → c u z ∈ P u

noncomputable def side : Board x y → Bool := Sum.elim (fun _ => true) (fun _ => false)
noncomputable def rank : Board x y → ℕ := Sum.elim Fin.val Fin.val

lemma ranked {p : Fin x → Fin k} {u v t : Fin x} (h : v.val ≤ u.val)
    (distinct : p (max u t) ≠ p (max v t)) : p (max u t) = p u := by
  rcases le_total t u with l|l
  · rw [max_eq_left l]
  exact (distinct (by rw [max_eq_right l,max_eq_right ((Fin.le_def.mpr h).trans l)])).elim

lemma controlled (a : Fin x → Fin k) (d : Fin x → ℕ) (p : Fin x → Fin k)
    (b : Fin y → Fin k) (sorted : Monotone d) : Controlled (matrix a d p b) := by
  refine ⟨side,rank,Sum.elim (fun i => {p i,a i}) (fun j => {b j}),?_,?_⟩
  · rintro (i|j)
    · exact (card_insert_le ..).trans (by simp [limit,side])
    simp [limit,side]
  rintro (i|i) (j|j) sh h (t|t) ne <;> try cases sh
  · exact mem_insert.mpr (.inl (ranked (p := p) h ne))
  · change cell a d b i t ∈ ({p i,a i} : Finset _)
    by_cases g : t.val < d i
    · simp [cell,g]
    have l : ¬t.val < d j := fun e => g (e.trans_le (sorted (Fin.le_def.mpr h)))
    exact (ne (by simp [matrix,cell,l,g])).elim
  · change cell a d b t i ∈ ({b i} : Finset _)
    by_cases g : i.val < d t
    · have l : j.val < d t := lt_of_le_of_lt h g
      exact (ne (by simp [matrix,cell,l,g])).elim
    simp [cell,g]
  exact mem_singleton.mpr (ranked (p := b) h ne)

theorem realise (hk : 1 ≤ k) (big : 800000*k ≤ n) (w : Fin k → ℕ)
    (total : (∑ i, w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, (∀ i j, c i j = c j i) ∧
      (∀ i, mass c univ {i} = 2*w i) ∧ Controlled c := by
  let y := 400000*k
  let x := n-y
  have eq : x+y = n := by unfold x y;omega
  obtain ⟨a,d,p,b,st,bd,pay⟩ := schedule (x := x) (y := y) hk rfl (by unfold y at *;omega)
    w (by rwa [eq])
  let e := Fintype.equivOfCardEq (α := Fin n) (β := Board x y)
    (by simp [Board,Fintype.card_sum,eq])
  refine ⟨fun u v => matrix a d p b (e u) (e v),fun i j => symmetric _ _ _ _ _ _,?_,?_⟩
  · intro i
    rw [transfer_mass,matrix_mass _ _ _ _ bd,pay]
  obtain ⟨s,r,P,z,t⟩ := controlled a d p b st
  exact ⟨s ∘ e,r ∘ e,P ∘ e,fun _ => z _,fun _ _ h l _ => t _ _ h l _⟩

end Rainbow.Stairs
