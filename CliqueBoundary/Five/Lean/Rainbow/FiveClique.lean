import Rainbow.UpperTests
import Rainbow.Join

/-! Ten indexed edges. The first six connect four poles. -/
noncomputable section
open Finset
namespace Rainbow.Pent
open Routes
abbrev I := Fin 3
abbrev Four := Option I
abbrev W := Option Four
abbrev E := (I ⊕ I) ⊕ Four
abbrev Stem := Four ⊕ I

noncomputable def cyc (i : I) : I := if i = 0 then 1 else if i = 1 then 2 else 0
noncomputable def a : E → W := Sum.elim
  (Sum.elim (fun _ => some none) (fun i => some (some i))) (fun _ => none)
noncomputable def b : E → W := Sum.elim
  (Sum.elim (fun i => some (some i)) (fun i => some (some (cyc i)))) some
abbrev Target := Adj a b

theorem different : ∀ i, cyc i ≠ i := by decide
theorem cycle_inj : Function.Injective cyc := by
  change ∀ ⦃i j : I⦄, cyc i = cyc j → i = j
  decide

theorem no_loop : ∀ i, a i ≠ b i := by decide
theorem simple : ∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j := by
  set_option maxRecDepth 8000 in decide

theorem complete : Crown.Clique a b univ := by
  have all : ∀ x y : W, x ≠ y → ∃ i, (x = a i ∨ x = b i) ∧ (y = a i ∨ y = b i) := by
    set_option maxRecDepth 8000 in decide
  exact fun x _ y _ => all x y

theorem sizes : Fintype.card W = 5 ∧ Fintype.card E = 10 ∧
    Fintype.card (W ⊕ E) = 15 ∧ Fintype.card (E × Bool) = 20 := by
  simp [W,E,Four,I,Fintype.card_sum]

theorem upper : Crown.LogUpper Target := by
  apply Crown.log_upper no_loop
  intro fit
  have le := fit.bound no_loop complete
  rw [card_univ,sizes.1] at le
  omega

variable {V C : Type*} {c : V → V → C}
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
structure CrownFrame (c : V → V → C) (z : V) (f : Stem → V) (g : I → V) : Prop where
  mono : Function.Injective f
  out : ∀ x, f x ≠ z
  rich : ∀ v, Rich c 40 z (f (.inl v))
  mid : Function.Injective g
  new : ∀ i, g i ≠ z ∧ ∀ x, g i ≠ f x
  star : ∀ i j t u, c (f (.inl (pole i t))) (f (.inr i)) =
    c (f (.inl (pole j u))) (f (.inr j)) → i = j ∧ t = u
  loop : ∀ i j v w, v = i ∨ v = cyc i → w = j ∨ w = cyc j →
    c (f (.inl (some v))) (g i) = c (f (.inl (some w))) (g j) → i = j ∧ v = w
  split : ∀ i j t v, v = j ∨ v = cyc j →
    c (f (.inl (pole i t))) (f (.inr i)) ≠ c (f (.inl (some v))) (g j)

theorem from_frame {z : V} {f : Stem → V} {g : I → V}
    (sym : ∀ x y, c x y = c y x) (H : CrownFrame c z f g) :
    Graph.Copy c univ Target := by
  let r : W → V := fun x => Option.elim x z (fun v => f (.inl v))
  let m : E → V := Sum.elim (Sum.elim (fun i => f (.inr i)) g) (fun _ => z)
  let K : Finset E := univ.image Sum.inl
  have inj : Function.Injective r := by
    rintro (_|x) (_|y) e
    · rfl
    · exact ((H.out _) e.symm).elim
    · exact ((H.out _) e).elim
    exact congrArg some (Sum.inl.inj (H.mono (show f (.inl x) = f (.inl y) from e)))
  have star {x : W} {i : I} (hx : End a b (.inl (.inl i)) x) :
      ∃ t, x = some (pole i t) := by
    rcases hx with e|e
    · exact ⟨false,e⟩
    exact ⟨true,e⟩
  have loop {x : W} {i : I} (hx : End a b (.inl (.inr i)) x) :
      ∃ v, x = some (some v) ∧ (v = i ∨ v = cyc i) := by
    rcases hx with e|e
    · exact ⟨i,e,.inl rfl⟩
    exact ⟨cyc i,e,.inr rfl⟩
  have pre : Routes.Placed c a b r m K := by
    constructor
    · rintro _ h x
      obtain ⟨i|i,_,rfl⟩ := mem_image.mp h
      · cases x with
        | none => exact H.out _
        | some w => exact fun e => Sum.inr_ne_inl (H.mono (show f (.inr i) = f (.inl w) from e))
      cases x with
      | none => exact (H.new i).1
      | some w => exact (H.new i).2 _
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
  have cross (i) (hi : i ∉ K) : Rich c 40 (r (a i)) (r (b i)) := by
    cases i with
    | inl e => exact (hi (mem_image_of_mem _ (mem_univ e))).elim
    | inr v => exact H.rich v
  obtain ⟨m',p,_,_⟩ := extend_paths (P := fun _ => ∅) (L := fun _ => ∅)
    pre (by simp [Clear]) cross (by intros; simp [sizes.1,sizes.2.1]) univ (subset_univ _)
  exact realize_copy sym inj p

end Rainbow.Pent
