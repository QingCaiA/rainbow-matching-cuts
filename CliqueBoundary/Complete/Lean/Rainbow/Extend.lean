import Rainbow.Subdivide

/-! Extend a initial placement while keeping every old middle vertex.
Each edge can have its own forbidden colours and middle vertices. -/
noncomputable section
namespace Rainbow.Routes
open Finset
open scoped Classical
variable {W E V C : Type*} {c : V → V → C} {a b : E → W} {d : ℕ}
variable [Fintype W] [Fintype E]

def Clear (c : V → V → C) (a b : E → W) (f : W → V) (g : E → V)
    (P : E → Finset V) (L : E → Finset C) (I : Finset E) :=
  ∀ i ∈ I, g i ∉ P i ∧ ∀ x, End a b i x → c (f x) (g i) ∉ L i

theorem extend_paths {f : W → V} {g₀ : E → V} {K : Finset E}
    {P : E → Finset V} {L : E → Finset C}
    (pre : Placed c a b f g₀ K) (free : Clear c a b f g₀ P L K)
    (rich : ∀ i ∉ K, Rich c d (f (a i)) (f (b i)))
    (room : ∀ i ∉ K, Fintype.card W + 3*(Fintype.card E - 1) +
      (P i).card + (L i).card ≤ d) (I : Finset E) (sub : K ⊆ I) :
    ∃ g, Placed c a b f g I ∧ Clear c a b f g P L I ∧ ∀ j ∈ K, g j = g₀ j := by
  classical
  induction I using Finset.strongInductionOn with
  | _ U ih =>
    by_cases u : U ⊆ K
    · have : U = K := Subset.antisymm u sub
      subst U
      exact ⟨g₀,pre,free,fun _ _ => rfl⟩
    obtain ⟨i,hiU,hiK⟩ := not_subset.mp u
    let I := U.erase i
    have hi : i ∉ I := by simp [I]
    have tail : K ⊆ I := fun j hj => mem_erase.mpr
      ⟨fun e => hiK (e ▸ hj),sub hj⟩
    obtain ⟨g,hg,clear,agree⟩ := ih I (erase_ssubset hiU) tail
    rw [show U = insert i I from (insert_erase hiU).symm]
    let T := univ.image f ∪ I.image g
    let left := I.image (fun j => c (f (a j)) (g j))
    let right := I.image (fun j => c (f (b j)) (g j))
    let Q := T.image (c (f (a i))) ∪ (left ∪ right)
    let F := Q ∪ ((P i).image (c (f (a i))) ∪ L i)
    have small : F.card ≤ d := by
      have u : T.card ≤ (univ : Finset W).card + I.card :=
        (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
      have z : Q.card ≤ T.card + (I.card + I.card) :=
        (card_union_le _ _).trans (Nat.add_le_add card_image_le
          ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))
      rw [card_univ] at u
      have hj : I.card = U.card - 1 := card_erase_of_mem hiU
      have hu := card_le_univ U
      have := room i hiK
      apply le_trans (card_union_le _ _)
      have l : ((P i).image (c (f (a i))) ∪ L i).card ≤ (P i).card + (L i).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
      omega
    obtain ⟨v,_,_,diff,l,r⟩ := rich i hiK F small
    have new : v ∉ T := fun h => l (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ h)))
    have avoid (x : W) (hx : End a b i x) : c (f x) v ∉ F := by
      rcases hx with rfl|rfl
      · exact l
      exact r
    have old (j : E) (hj : j ∈ I) (x : W) (hx : End a b j x) : c (f x) (g j) ∈ F := by
      apply mem_union_left
      apply mem_union_right
      rcases hx with rfl|rfl
      · exact mem_union_left _ (mem_image_of_mem (fun j => c (f (a j)) (g j)) hj)
      exact mem_union_right _ (mem_image_of_mem (fun j => c (f (b j)) (g j)) hj)
    let h := Function.update g i v
    have at_i : h i = v := Function.update_self ..
    have eq (j : E) (hj : j ∈ I) : h j = g j :=
      Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    have out (j : E) (hj : j ∈ I) : v ≠ g j :=
      fun e => new (mem_union_right _ (mem_image.mpr ⟨j,hj,e.symm⟩))
    have pass : Clear c a b f h P L (insert i I) := by
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [at_i]
        exact ⟨fun p => l (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ p))),
          fun x hx z => avoid x hx (mem_union_right _ (mem_union_right _ z))⟩
      rw [eq j hj]
      exact clear j hj
    refine ⟨h,⟨?_,?_,?_⟩,pass,fun j hj => (eq j (tail hj)).trans (agree j hj)⟩
    · intro j hj x
      rcases mem_insert.mp hj with rfl|hj
      · rw [at_i]
        exact fun e => new (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,e.symm⟩))
      rw [eq j hj]
      exact hg.fresh j hj x
    · intro j hj0 k hk0 e
      rcases mem_insert.mp hj0 with rfl|hj <;> rcases mem_insert.mp hk0 with rfl|hk
      · rfl
      · rw [at_i,eq k hk] at e
        exact (out _ hk e).elim
      · rw [at_i,eq j hj] at e
        exact (out _ hj e.symm).elim
      rw [eq j hj,eq k hk] at e
      exact hg.inj hj hk e
    intro j hj0 k hk0 x y hx hy e
    rcases mem_insert.mp hj0 with rfl|hj <;> rcases mem_insert.mp hk0 with rfl|hk
    · rw [at_i] at e
      refine ⟨rfl,?_⟩
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · rfl
      · exact (diff e).elim
      · exact (diff e.symm).elim
      rfl
    · rw [at_i,eq k hk] at e
      exact (avoid x hx (e.symm ▸ old k hk y hy)).elim
    · rw [at_i,eq j hj] at e
      exact (avoid y hy (e ▸ old j hj x hx)).elim
    rw [eq j hj,eq k hk] at e
    exact hg.unique j hj k hk x y hx hy e
end Rainbow.Routes
