import Rainbow.Spokes
import Rainbow.SplitForest

/-! Closing one extra edge with a reserved star. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open scoped Classical

variable {W E V C : Type*} {c : V → V → C} {a b : E → W}
    {D I : Finset E} {K : Finset W} {T : Finset V} {s h : ℕ} {z : V}

/-- No cap or sparsity assumption is needed once the star is available.
The old middle vertices are unchanged. -/
theorem close_at {f : W → V} {g : E → V}
    (sym : ∀ x y, c x y = c y x)
    (old : Placed c a b f g D) (extra : (I \ D).card ≤ 1)
    (out : ∀ x, z ≠ f x) (fresh : ∀ i ∈ D, g i ≠ z)
    (labels : Function.Injective (fun x => c z (f x)))
    (safe : ∀ i ∈ D, ∀ x, End a b i x → ∀ y, c (f x) (g i) ≠ c z (f y)) :
    Placed c a b f (fun i => if i ∈ D then g i else z) I := by
  have one (i : E) (hi : i ∈ I) (ni : i ∉ D) (j : E) (hj : j ∈ I) (nj : j ∉ D) :
      i = j := card_le_one.mp extra i (mem_sdiff.mpr ⟨hi,ni⟩) j (mem_sdiff.mpr ⟨hj,nj⟩)
  constructor
  · intro i _ x
    by_cases u : i ∈ D
    · rw [if_pos u]
      exact old.fresh i u x
    rw [if_neg u]
    exact out x
  · intro i hi j hj e
    by_cases u : i ∈ D <;> by_cases v : j ∈ D <;> simp only [u,v,if_true,if_false] at e
    · exact old.inj u v e
    · exact (fresh i u e).elim
    · exact (fresh j v e.symm).elim
    exact one i hi u j hj v
  intro i hi j hj x y hx hy e
  by_cases u : i ∈ D <;> by_cases v : j ∈ D <;> simp only [u,v,if_true,if_false] at e
  · exact old.unique i u j v x y hx hy e
  · exact (safe i u x hx y (e.trans (sym _ _))).elim
  · exact (safe j v y hy x (e.symm.trans (sym _ _))).elim
  exact ⟨one i hi u j hj v, labels ((sym _ _).trans (e.trans (sym _ _)))⟩

variable [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq C] [Fintype C]

theorem close_one {F : Finset C} (sym : ∀ x y, c x y = c y x) (cap : ∀ i, mass c T {i} ≤ 2*(s*s))
    (slope : ∀ x ∈ T, mass c (insert z T) {c z x} ≤ 2*s) (out : z ∉ T)
    (cut : Almost a b K D) (ne : ∀ i, a i ≠ b i)
    (size : Fintype.card W + 3*Fintype.card E + F.card + 3 ≤ h)
    (big : spokeCost h * s ≤ T.card) (pos : 1 ≤ s) :
    ∃ (f : W → V) (g : E → V), (∀ x, f x ∈ T) ∧ Function.Injective f ∧
      Placed c a b f g (internal a b Kᶜ) ∧ (∀ i ∈ internal a b Kᶜ, g i ∈ insert z T) ∧
      ∀ i ∈ internal a b Kᶜ, ∀ x, End a b i x → c (f x) (g i) ∉ F := by
  obtain ⟨f,g,loc,inj,old,inside,avoid,clear,labels,safe⟩ :=
    spoke_grove (F := F) sym cap slope out cut.forest ne size big pos
  have sep (x : W) : z ≠ f x := fun e => out (e.symm ▸ loc x)
  have away (i : E) (hi : i ∈ D) : g i ≠ z := fun e => out (e ▸ inside i hi)
  refine ⟨f,_,loc,inj,close_at sym old cut.extra sep away labels safe,?_,?_⟩
  case refine_2 =>
    intro i _ x hx
    by_cases e : i ∈ D
    · rw [if_pos e]; exact clear i e x hx
    rw [if_neg e,sym]; exact avoid x
  intro i _
  by_cases e : i ∈ D
  · rw [if_pos e]
    exact mem_insert_of_mem (inside i e)
  rw [if_neg e]
  exact mem_insert_self ..

/-- With no external roots this gives a complete subdivision of a forest
with at most one additional edge, including an additional parallel edge. -/
theorem one_extra_copy (sym : ∀ x y, c x y = c y x)
    (cap : ∀ i, mass c T {i} ≤ 2*(s*s))
    (slope : ∀ x ∈ T, mass c (insert z T) {c z x} ≤ 2*s) (out : z ∉ T)
    (wood : Wood a b D) (extra : Dᶜ.card ≤ 1) (ne : ∀ i, a i ≠ b i)
    (size : Fintype.card W + 3*Fintype.card E + 3 ≤ h)
    (big : spokeCost h * s ≤ T.card) (pos : 1 ≤ s) :
    Graph.Copy c univ (Adj a b) := by
  have eq : internal a b (∅ : Finset W)ᶜ = univ := by simp [internal]
  have cut : Almost a b ∅ D :=
    ⟨by simp,by rw [eq]; exact subset_univ _,wood,by rw [eq]; exact extra⟩
  obtain ⟨f,g,_,inj,placed,_⟩ := close_one (F := ∅) sym cap slope out cut ne (by simpa using size) big pos
  rw [eq] at placed
  exact realize_copy sym inj placed

end Rainbow.Routes
