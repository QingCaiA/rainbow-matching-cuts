import Rainbow.BigHub
/-! A subdivision of K₆ minus one edge. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {θ : C} {T U : Finset (V × V)} {z : V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}

variable {x y w s v : V} {J : Finset C} {b : ℕ}


noncomputable def scale (X : Finset V) := X.card/300000
def Dark (c : V → V → C) (X : Finset V) (v : V) :=
  ∃ i, Book.Star c X (scale X) v i
noncomputable def levy (A h : ℕ) := 10^13*(A/h+1)
noncomputable def labelCost := (600000*50 : ℕ)

lemma line_size (c : V → V → C) (X : Finset V) (v : V) (i : C) :
    count X (fun t => c v t = i) ≤ (nbr c X {i} v).card + 1 := by
  apply le_trans _ (card_insert_le v _)
  apply card_le_card
  intro t h
  obtain ⟨ht,l⟩ := mem_sel.mp h
  by_cases e : v = t
  · exact mem_insert.mpr (.inl e.symm)
  exact mem_insert_of_mem (mem_nbr.mpr ⟨ht,e,mem_singleton.mpr l⟩)

namespace HubData
variable (H : HubData c θ S B b A z X)
include H

lemma scale_hi : 2*10^6*b ≤ scale X := by
  have x := H.huge
  unfold scale
  omega
lemma scale_lo : X.card ≤ 600000*scale X := by
  have x := H.huge
  have p := H.caps.pos
  unfold scale
  omega
lemma is_dark (xs : x ∈ S) (out : x ∉ clan c θ S z) (poor : ¬Served c θ S X z x) :
    Dark c X x := by
  obtain ⟨i,h⟩ := H.dominant xs out poor
  refine ⟨i,?_⟩
  have l := line_size c X x i
  have sz := H.huge
  have bp := H.caps.pos
  unfold Book.Star scale
  omega

lemma dark_charge (xs : x ∈ S) (out : x ∉ clan c θ S z)
    (sub : Y ⊆ S) (sm : m ≤ b)
    (small : ∀ i ∈ J, mass c S {i} ≤ 2*m)
    (many : ∀ y ∈ Y, x ≠ y ∧ c x y ∈ J ∧ Dark c X y)
    (per : ∀ i ∈ J, count Y (fun y => c x y = i) ≤ D) :
    Y.card ≤ labelCost*D + levy A X.card := by
  let a := scale X
  have p := H.scale_hi
  have h := H.huge
  have bp := H.caps.pos
  have pa : 0 < a := by unfold a;omega
  have xp : 0 < X.card := by omega
  obtain ⟨O⟩ := off_rich c S 50
  let L := Routes.lists O X a x
  have bd : L.card ≤ labelCost := Routes.short_lists O H.sub xs H.scale_lo pa
  let U := sel Y (fun y => c x y ∉ L)
  have cut : U ⊆ Y := fun _ u => (mem_sel.mp u).1
  have split : Y.card ≤ labelCost*D + U.card := by
    have f : count Y (fun y => c x y ∈ L) ≤ labelCost*D := by
      apply le_trans _ (Nat.mul_le_mul_right _ bd)
      apply by_label Y L _ (c x) _ (fun _ _ u => u)
      intro i _
      by_cases e : i ∈ J
      · exact (smaller (fun _ _ h => h.2)).trans (per i e)
      have nil : sel Y (fun y => c x y ∈ L ∧ c x y = i) = ∅ := by
        refine eq_empty_iff_forall_not_mem.mpr fun y hy => e ?_
        rw [← (mem_sel.mp hy).2.2]
        exact (many _ (mem_sel.mp hy).1).2.1
      simp only [count,nil,card_empty,Nat.zero_le]
    exact (split_count (fun y => c x y ∈ L) (fun y => c x y ∉ L)
      (fun _ _ => em _)).trans (Nat.add_le_add_right f _)
  have pick (y) : ∃ i, y ∈ U → Star c X a y i := by
    by_cases e : y ∈ U
    · obtain ⟨i,l⟩ := (many _ (cut e)).2.2
      exact ⟨i,fun _ => l⟩
    exact ⟨c x x,fun u => (e u).elim⟩
  choose r hi using pick
  let s := 600000*(A/X.card+1)
  have paid : A ≤ a*s := by
    have h₁ : A < A/X.card*X.card+X.card := Nat.lt_div_mul_add xp
    have h₂ := Nat.mul_le_mul_right (A/X.card+1) H.scale_lo
    unfold a s;linarith only [h₁,h₂]
  have rare (y) (hy : y ∈ U) : x ≠ y ∧ c x y ≠ r y ∧ c x y ∉ L := by
    obtain ⟨ne,col,_⟩ := many _ (cut hy)
    refine ⟨ne,?_,(mem_sel.mp hy).2⟩
    intro e
    have d : (nbr c X {r y} y).card ≤ m := (card_le_card (filter_subset_filter _ H.sub)).trans
      (degree_bound H.caps.sym (sub (cut hy)) (small (r y) (e ▸ col)))
    have big : 10*scale X < (nbr c X {r y} y).card := hi y hy
    omega
  have fee := Routes.unlisted H.caps O H.sub (cut.trans sub) xs hi (star_fiber H.caps H.sub (cut.trans sub) hi pa paid)
    ((H.few xs out).trans p) rare
  have good : U.card ≤ levy A X.card := by
    apply Nat.le_of_mul_le_mul_right _ pa
    have g := Nat.mul_le_mul_right (50*s) H.scale_lo
    unfold levy a s at *
    linarith only [fee,g,Nat.zero_le (scale X*(A/X.card+1))]
  exact split.trans (Nat.add_le_add_left good _)

lemma levy_le : levy A X.card ≤ 10^14*(Nat.sqrt A+1) := by
  have g := Nat.lt_succ_sqrt A
  have cap := H.caps.sq
  have huge := H.huge
  have l : Nat.sqrt A ≤ b := Nat.mul_self_le_mul_self_iff.mp ((Nat.sqrt_le _).trans (by rw [← sq];exact cap))
  have t : A/X.card ≤ Nat.sqrt A+1 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < X.card by omega)
    apply le_trans (Nat.div_mul_le_self _ _)
    exact g.le.trans (Nat.mul_le_mul_left _ (by omega))
  unfold levy;omega

end HubData
end Rainbow.Diamond
