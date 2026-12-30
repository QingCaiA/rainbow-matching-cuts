import Rainbow.Sprout
import Rainbow.MatchHub
import Rainbow.Pruning
/-! Bookkeeping for leaf insertion with at most two old incidences. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes.Port
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {m A k d q h : ℕ}
    {T U : Finset (V × V)}

variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}
  {I P : Finset V} {K X : Finset W} {D J : Finset E} {F : Finset C}
  {f : W → V} {g : E → V}

noncomputable def part (a b : E → W) (J : Finset E) (X : Finset W) := J ∩ internal a b X

structure Built (c : V → V → C) (a b : E → W) (f : W → V) (g : E → V)
    (X : Finset W) (A : Finset E) (S : Finset V) (F : Finset C) : Prop where
  inj : Set.InjOn f ↑X
  mid : ∀ i ∈ A, g i ∈ S
  out : ∀ i ∈ A, ∀ x ∈ X, g i ≠ f x
  mono : Set.InjOn g ↑A
  clear : ∀ i ∈ A, ∀ z, End a b i z → c (f z) (g i) ∉ F
  uniq : ∀ i ∈ A, ∀ j ∈ A, ∀ z t, End a b i z → End a b j t →
    c (f z) (g i) = c (f t) (g j) → i = j ∧ z = t

lemma mem_ink (c : V → V → C) (f : W → V) (g : E → V)
    {i} (hi : i ∈ D) {z} (hz : End a b i z) : c (f z) (g i) ∈ inks c a b f g D := by
  rcases hz with rfl|rfl
  · exact mem_union_left _ (mem_image_of_mem _ hi)
  exact mem_union_right _ (mem_image_of_mem _ hi)

lemma extend_built {v : W} (no : v ∉ X) (old : Built c a b f g X D S F)
    (ends : ∀ i ∈ D, ∀ z, End a b i z → z ∈ X)
    (inX : ∀ i ∈ J \ D, ∀ y, End a b i y → y ∈ insert v X)
    (tag : E → Bool) (mono : Set.InjOn tag ↑(J \ D))
    {p : Bool → V} (other : ∀ i ∈ J \ D, ∀ z, End a b i z → z ≠ v → f z = p (tag i))
    {x : V} {w : Bool → V}
    (step : Step c S (X.image f ∪ D.image g) (F ∪ inks c a b f g D) p x w) :
    ∃ g', Built c a b (Function.update f v x) g' (insert v X) J S F := by
  let u := Function.update f v x
  let l (i) := if i ∈ D then g i else w (tag i)
  have uv : u v = x := Function.update_self ..
  have eq (z) (hz : z ∈ X) : u z = f z :=
    Function.update_of_ne (show z ≠ v by rintro rfl; contradiction) ..
  have lo (i) (hi : i ∈ D) : l i = g i := if_pos hi
  have ln (i) (hi : i ∉ D) : l i = w (tag i) := if_neg hi
  have new (i) (hi : i ∈ J \ D) (z) (hz : End a b i z) :
      u z = x ∨ u z = p (tag i) := by
    by_cases h : z = v
    · exact .inl (by rw [h,uv])
    exact .inr ((Function.update_of_ne h ..).trans (other i hi z hz h))
  have root (z) (hz : z ∈ X) : x ≠ f z :=
    fun h => step.root (mem_union_left _ (mem_image.mpr ⟨z,hz,h.symm⟩))
  have inj : Set.InjOn u ↑(insert v X) := by
    intro z hz t ht e
    rcases mem_insert.mp hz with l|a <;> rcases mem_insert.mp ht with n|b'
    · exact l.trans n.symm
    · rw [l,uv,eq _ b'] at e; exact (root _ b' e).elim
    · rw [n,uv,eq _ a] at e; exact (root _ a e.symm).elim
    rw [eq _ a,eq _ b'] at e
    exact old.inj a b' e
  have miss (i) (hi : i ∈ D) (j) : g i ≠ w (tag j) := fun h =>
    (step.loc _).2.1 (mem_union_right _ (mem_image.mpr ⟨i,hi,h⟩))
  have diff (i) (hi : i ∈ D) (j) (hj : j ∈ J \ D) (z t)
      (hz : End a b i z) (ht : End a b j t) :
      c (u z) (l i) ≠ c (u t) (l j) := by
    rw [eq _ (ends i hi z hz),lo i hi,ln j (mem_sdiff.mp hj).2]
    exact fun e => step.fresh _ _ (new _ hj _ ht)
      (mem_union_right _ (e ▸ mem_ink c f g hi hz))
  refine ⟨l,inj,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases d : i ∈ D
    · rw [lo i d]; exact old.mid i d
    rw [ln i d]; exact (step.loc _).1
  · intro i hi z hz
    change l i ≠ u z
    by_cases d : i ∈ D
    · rw [lo i d]
      rcases mem_insert.mp hz with rfl|hz
      · rw [uv]
        exact fun e => step.root (mem_union_right _ (mem_image.mpr ⟨i,d,e⟩))
      rw [eq z hz]; exact old.out i d z hz
    rw [ln i d]
    rcases mem_insert.mp hz with rfl|hz
    · rw [uv]; exact (step.loc _).2.2
    rw [eq z hz]
    exact fun e => (step.loc _).2.1 (mem_union_left _ (mem_image.mpr ⟨z,hz,e.symm⟩))
  · intro i hi j hj e
    by_cases d : i ∈ D <;> by_cases b' : j ∈ D
    · rw [lo i d,lo j b'] at e; exact old.mono d b' e
    · rw [lo i d,ln j b'] at e; exact (miss _ d _ e).elim
    · rw [ln i d,lo j b'] at e; exact (miss _ b' _ e.symm).elim
    rw [ln i d,ln j b'] at e
    exact mono (mem_sdiff.mpr ⟨hi,d⟩) (mem_sdiff.mpr ⟨hj,b'⟩) (step.distinct e)
  · intro i hi z hz
    change c (u z) (l i) ∉ F
    by_cases d : i ∈ D
    · rw [eq _ (ends i d z hz),lo i d]; exact old.clear i d z hz
    rw [ln i d]
    exact fun e => step.fresh _ _ (new i (mem_sdiff.mpr ⟨hi,d⟩) _ hz) (mem_union_left _ e)
  intro i hi j hj z t hz ht e
  change c (u z) (l i) = c (u t) (l j) at e
  by_cases d : i ∈ D <;> by_cases b' : j ∈ D
  · rw [lo i d,lo j b',eq _ (ends i d z hz),eq _ (ends j b' t ht)] at e
    exact old.uniq i d j b' z t hz ht e
  · exact (diff i d j (mem_sdiff.mpr ⟨hj,b'⟩) z t hz ht e).elim
  · exact (diff j b' i (mem_sdiff.mpr ⟨hi,d⟩) t z ht hz e.symm).elim
  rw [ln i d,ln j b'] at e
  have ii : i ∈ J \ D := mem_sdiff.mpr ⟨hi,d⟩
  have jj : j ∈ J \ D := mem_sdiff.mpr ⟨hj,b'⟩
  obtain ⟨l₁,l₂⟩ := step.unique _ _ _ _ (new _ ii _ hz) (new _ jj _ ht) e
  exact ⟨mono ii jj l₁,inj (inX i ii z hz) (inX j jj t ht) l₂⟩

end Rainbow.Routes.Port
