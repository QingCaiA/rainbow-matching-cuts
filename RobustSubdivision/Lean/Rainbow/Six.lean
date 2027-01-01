import Rainbow.UpperTests
import Rainbow.Join

/-! Fourteen indexed edges. The first six connect four poles. -/
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes
abbrev I := Fin 3
abbrev Four := Option I
abbrev W := Bool ⊕ Four
abbrev E := (I ⊕ I) ⊕ (Bool × Four)
abbrev Stem := Four ⊕ I

noncomputable def cyc (i : I) : I := if i = 0 then 1 else if i = 1 then 2 else 0
noncomputable def a : E → W := Sum.elim
  (Sum.elim (fun _ => Sum.inr none) (fun i => Sum.inr (some i))) (fun p => Sum.inl p.1)
noncomputable def b : E → W := Sum.elim
  (Sum.elim (fun i => Sum.inr (some i)) (fun i => Sum.inr (some (cyc i)))) (fun p => Sum.inr p.2)
abbrev Target := Adj a b

theorem different : ∀ i, cyc i ≠ i := by decide
theorem cycle_inj : Function.Injective cyc := by
  change ∀ ⦃i j : I⦄, cyc i = cyc j → i = j
  decide

theorem no_loop : ∀ i, a i ≠ b i := by decide
theorem simple : ∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j := by
  set_option maxRecDepth 8000 in decide

/- The only two nonadjacent distinct poles are the two left summands. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem adjacency :
    ∀ x y : W, x ≠ y →
      ((∃ i, (x = a i ∨ x = b i) ∧ (y = a i ∨ y = b i)) ↔
        ¬ ((x = .inl false ∧ y = .inl true) ∨ (x = .inl true ∧ y = .inl false))) := by
  decide

theorem sizes : Fintype.card W = 6 ∧ Fintype.card E = 14 ∧
    Fintype.card (W ⊕ E) = 20 ∧ Fintype.card (E × Bool) = 28 := by
  simp [W,E,Four,I,Fintype.card_sum]

theorem upper : Crown.LogUpper Target := by
  apply Crown.five_upper no_loop (U := univ.erase (.inl true))
  · intro x hx y hy e
    apply (adjacency _ _ e).mpr
    rintro (⟨_,rfl⟩|⟨rfl,_⟩)
    · exact (mem_erase.mp hy).1 rfl
    exact (mem_erase.mp hx).1 rfl
  rw [card_erase_of_mem (mem_univ _),card_univ,sizes.1]

variable {V C : Type*} {c : V → V → C} {θ : C}

/-- A placed subdivision with the erased colour expressly forbidden. -/
def Safe (c : V → V → C) (θ : C) := Done c a b ∅ {θ}

def Ready (c : V → V → C) (z : Bool → V) (x : V) :=
  ∀ i, Rich c 50 (z i) x

def Away (z : Bool → V) (x : V) := ∀ i, x ≠ z i

lemma ready_away {z : Bool → V} {x : V} (r : Ready c z x) : Away z x :=
  fun i => (distinct (r i)).symm

noncomputable def pole (i : I) (t : Bool) : Four := if t then some i else none
noncomputable def tree (u v : Stem) : Prop :=
  ∃ i : I, ∃ t : Bool, (u = .inl (pole i t) ∧ v = .inr i) ∨
    (v = .inl (pole i t) ∧ u = .inr i)

lemma tree_symm (u v : Stem) (e : tree u v) : tree v u := by
  obtain ⟨i,t,h⟩ := e
  exact ⟨i,t,h.symm⟩

lemma tree_irrefl (u : Stem) : ¬tree u u := by
  rintro ⟨i,t,⟨rfl,e⟩|⟨rfl,e⟩⟩ <;> cases e

noncomputable def height : Stem → ℕ := Sum.elim (fun i => if i = none then 0 else 2) (fun _ => 1)

lemma tree_thin (S : Finset Stem) (h : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, tree x y → tree x z → y = z := by
  obtain ⟨x,hx,max⟩ := exists_max_image S height h
  refine ⟨x,hx,?_⟩
  intro y hy z hz e d
  have s := max y hy
  have t := max z hz
  obtain ⟨i,r,g⟩ := e
  obtain ⟨j,l,u⟩ := d
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases u with ⟨h₁,h₂⟩|⟨h₂,h₁⟩ <;> subst z <;>
    cases r <;> cases l <;> simp [height,pole] at s t h₁ ⊢
  simp_all

/-- A placement of a star of three length-two paths and its three closing paths. -/
structure CrownFrame (c : V → V → C) (z : Bool → V) (f : Stem → V) (g : I → V) : Prop where
  mono : Function.Injective f
  out : ∀ x, Away z (f x)
  rich : ∀ v, Ready c z (f (.inl v))
  mid : Function.Injective g
  new : ∀ i, Away z (g i) ∧ ∀ x, g i ≠ f x
  star : ∀ i j t u, c (f (.inl (pole i t))) (f (.inr i)) =
    c (f (.inl (pole j u))) (f (.inr j)) → i = j ∧ t = u
  loop : ∀ i j v w, v = i ∨ v = cyc i → w = j ∨ w = cyc j →
    c (f (.inl (some v))) (g i) = c (f (.inl (some w))) (g j) → i = j ∧ v = w
  split : ∀ i j t v, v = j ∨ v = cyc j →
    c (f (.inl (pole i t))) (f (.inr i)) ≠ c (f (.inl (some v))) (g j)

theorem from_frame {z : Bool → V} {f : Stem → V} {g : I → V}
    (_sym : ∀ x y, c x y = c y x) (zi : Function.Injective z) (H : CrownFrame c z f g)
    (st : ∀ i t, c (f (.inl (pole i t))) (f (.inr i)) ≠ θ)
    (cy : ∀ i v, v = i ∨ v = cyc i → c (f (.inl (some v))) (g i) ≠ θ) :
    Safe c θ := by
  let r : W → V := Sum.elim z (fun v => f (.inl v))
  let m : E → V := Sum.elim (Sum.elim (fun i => f (.inr i)) g) (fun _ => z false)
  let K : Finset E := univ.image Sum.inl
  have inj : Function.Injective r := by
    rintro (i|x) (j|y) e
    · exact congrArg Sum.inl (zi e)
    · exact ((H.out _ _) e.symm).elim
    · exact ((H.out _ _) e).elim
    exact congrArg Sum.inr (Sum.inl.inj (H.mono (show f (.inl x) = f (.inl y) from e)))
  have star {x : W} {i : I} (hx : End a b (.inl (.inl i)) x) :
      ∃ t, x = .inr (pole i t) := by
    rcases hx with e|e
    · exact ⟨false,e⟩
    exact ⟨true,e⟩
  have loop {x : W} {i : I} (hx : End a b (.inl (.inr i)) x) :
      ∃ v, x = .inr (some v) ∧ (v = i ∨ v = cyc i) := by
    rcases hx with e|e
    · exact ⟨i,e,.inl rfl⟩
    exact ⟨cyc i,e,.inr rfl⟩
  have pre : Routes.Placed c a b r m K := by
    constructor
    · rintro _ h x
      obtain ⟨i|i,_,rfl⟩ := mem_image.mp h
      · cases x with
        | inl j => exact H.out _ j
        | inr w => exact fun e => Sum.inr_ne_inl (H.mono (show f (.inr i) = f (.inl w) from e))
      cases x with
      | inl j => exact (H.new i).1 j
      | inr w => exact (H.new i).2 _
    · intro i hi j hj e
      obtain ⟨i|i,_,rfl⟩ := mem_image.mp hi <;> obtain ⟨j|j,_,rfl⟩ := mem_image.mp hj
      · exact congrArg Sum.inl (H.mono (show f (.inr i) = f (.inr j) from e) |>
          Sum.inr.inj |> congrArg Sum.inl)
      · exact ((H.new j).2 _ e.symm).elim
      · exact ((H.new i).2 _ e).elim
      exact congrArg (fun t => (Sum.inl (.inr t) : E)) (H.mid e)
    intro i hi j hj x y hx hy e
    obtain ⟨i|i,_,rfl⟩ := mem_image.mp hi <;> obtain ⟨j|j,_,rfl⟩ := mem_image.mp hj
    · obtain ⟨t,rfl⟩ := star hx
      obtain ⟨u,rfl⟩ := star hy
      obtain ⟨rfl,rfl⟩ := H.star i j t u e
      exact ⟨rfl,rfl⟩
    · obtain ⟨t,rfl⟩ := star hx
      obtain ⟨v,rfl,h⟩ := loop hy
      exact (H.split i j t v h e).elim
    · obtain ⟨v,rfl,h⟩ := loop hx
      obtain ⟨t,rfl⟩ := star hy
      exact (H.split j i t v h e.symm).elim
    obtain ⟨v,rfl,h⟩ := loop hx
    obtain ⟨w,rfl,l⟩ := loop hy
    obtain ⟨rfl,rfl⟩ := H.loop i j v w h l e
    exact ⟨rfl,rfl⟩
  have cross (i) (hi : i ∉ K) : Rich c 50 (r (a i)) (r (b i)) := by
    cases i with
    | inl e => exact (hi (mem_image_of_mem _ (mem_univ e))).elim
    | inr v => exact H.rich v.2 v.1
  have clear : Clear c a b r m (fun _ => ∅) (fun _ => {θ}) K := by
    intro j hj
    obtain ⟨i|i,_,rfl⟩ := mem_image.mp hj
    · refine ⟨not_mem_empty _,fun x hx => ?_⟩
      obtain ⟨t,rfl⟩ := star hx
      exact fun e => st i t (mem_singleton.mp e)
    refine ⟨not_mem_empty _,fun x hx => ?_⟩
    obtain ⟨v,rfl,h⟩ := loop hx
    exact fun e => cy i v h (mem_singleton.mp e)
  obtain ⟨m',p,l,_⟩ := extend_paths pre clear cross (by intros; simp [sizes.1,sizes.2.1])
    univ (subset_univ _)
  exact ⟨r,m',inj,p,fun _ => not_mem_empty _,l⟩

end Rainbow.Diamond

