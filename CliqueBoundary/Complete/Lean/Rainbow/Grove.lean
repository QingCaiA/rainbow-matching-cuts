import Rainbow.Subdivide
import Rainbow.Peel
import Mathlib.Data.Fintype.Sum

/-! In a large set with capped colours one can lay out all the vertices of
a labelled forest and the separate middle vertices of its edges. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open scoped Classical
variable {W E V C X : Type*} {a b : E → W} {D : Finset E}
    {c : V → V → C} {T : Finset V} {F : Finset C} {h s : ℕ}

/-- Strict sparsity on all nonempty supports, counting edge indices. -/
def Wood (a b : E → W) (D : Finset E) : Prop :=
  ∀ U : Finset W, U.Nonempty → ∀ J ⊆ D, (∀ i ∈ J, a i ∈ U ∧ b i ∈ U) → J.card < U.card

private def halfEdges (a b : E → W) (D : Finset E) (u v : W ⊕ E) : Prop :=
  Sum.elim (fun x => Sum.elim (fun _ => False) (fun i => i ∈ D ∧ End a b i x) v)
    (fun i => Sum.elim (fun x => i ∈ D ∧ End a b i x) (fun _ => False) v) u

private def removes (G : X → X → Prop) :=
  ∀ U : Finset X, U.Nonempty → ∃ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G x y → G x z → y = z

private theorem half_leaf [Fintype W] (wood : Wood a b D) (ne : ∀ i, a i ≠ b i) :
    removes (halfEdges a b D) := by
  intro U pos
  by_contra! bad
  let L := univ.filter (fun x : W => Sum.inl x ∈ U)
  let J := D.filter (fun i => Sum.inr i ∈ U)
  have left (x : W) : x ∈ L ↔ Sum.inl x ∈ U := by simp [L]
  have right (i : E) : i ∈ J ↔ i ∈ D ∧ Sum.inr i ∈ U := mem_filter
  have live : L.Nonempty := by
    obtain ⟨x|i,hx⟩ := pos
    · exact ⟨x,(left x).mpr hx⟩
    obtain ⟨y|j,hy,_,_,e,_⟩ := bad _ hx
    · exact ⟨y,(left y).mpr hy⟩
    exact False.elim e
  have inside (i : E) (hi : i ∈ J) : a i ∈ L ∧ b i ∈ L := by
    obtain ⟨y|j,hy,z|k,hz,e,f,diff⟩ := bad _ ((right i).mp hi).2
    · have yz : y ≠ z := fun eq => diff (congrArg Sum.inl eq)
      change i ∈ D ∧ End a b i y at e
      change i ∈ D ∧ End a b i z at f
      replace hy := (left y).mpr hy
      replace hz := (left z).mpr hz
      rcases e.2 with rfl|rfl <;> rcases f.2 with rfl|rfl
      · exact (yz rfl).elim
      · exact ⟨hy,hz⟩
      · exact ⟨hz,hy⟩
      exact (yz rfl).elim
    · exact False.elim f
    · exact False.elim e
    exact False.elim e
  have two (x : W) (hx : x ∈ L) : 2 ≤ (J.filter (fun i => End a b i x)).card := by
    obtain ⟨y|j,hy,z|k,hz,e,f,diff⟩ := bad _ ((left x).mp hx)
    · exact False.elim e
    · exact False.elim e
    · exact False.elim f
    change j ∈ D ∧ End a b j x at e
    change k ∈ D ∧ End a b k x at f
    exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨(right j).mpr ⟨e.1,hy⟩,e.2⟩,
      k,mem_filter.mpr ⟨(right k).mpr ⟨f.1,hz⟩,f.2⟩,fun eq => diff (congrArg Sum.inr eq)⟩
  have ends (i : E) (hi : i ∈ J) : (L.filter (End a b i)).card = 2 := by
    have pair : L.filter (End a b i) = {a i, b i} := by
      ext x
      simp only [mem_filter,End,mem_insert,mem_singleton]
      exact ⟨fun z => z.2, fun z => ⟨by
        rcases z with rfl | rfl
        · exact (inside i hi).1
        exact (inside i hi).2,z⟩⟩
    simp [pair,ne i]
  have lo := sum_le_sum two
  have up := sum_congr (s₁ := J) (s₂ := J) rfl ends
  simp only [card_filter] at lo up
  rw [sum_comm (s := L) (t := J)] at lo
  rw [up,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at lo
  have := wood L live J (filter_subset _ _) inside
  omega

variable [DecidableEq V] [DecidableEq C]

private theorem deep_layer (sym : ∀ x y, c x y = c y x)
    (cap : ∀ i, mass c T {i} ≤ 2*(s*s)) (hh : 3 ≤ h)
    (big : 5*h^2*(s+1) < T.card) : (layer c h T h).Nonempty := by
  have caps : Caps c T ∅ (s+1) (s*s) :=
    ⟨sym,by omega,by nlinarith,cap,by simp⟩
  have step (j : ℕ) : T.card ≤ (layer c h T j).card + j*(5*h*(s+1)) := by
    induction j with
    | zero => simp [layer]
    | succ j ih =>
      have peel := core_loss (caps.sub (layer_sub c h T j) (Subset.refl _)) hh
        (show (∅ : Finset C).card ≤ h by simp)
      change (layer c h T j).card ≤ (layer c h T (j+1)).card + _ at peel
      rw [Nat.succ_mul]
      omega
  apply card_pos.mp
  have gain : h*(5*h*(s+1)) < T.card := by
    rw [show h*(5*h*(s+1)) = 5*h^2*(s+1) by ring]
    exact big
  exact Nat.pos_of_ne_zero fun z => by have := step h; omega

/-- A finite symmetric graph with a leaf in every nonempty restriction.
The set P may also pay one dummy colour for each isolated insertion. -/
private theorem grow_forest_layers {G : X → X → Prop}
    (und : ∀ x y, G x y → G y x) (irr : ∀ x, ¬ G x x) (thin : removes G)
    (sym : ∀ x y, c x y = c y x) (deep : (layer c h T h).Nonempty)
    (U : Finset X) (j : ℕ) (room : j + U.card + F.card ≤ h) :
    ∃ (f : X → V) (P : Finset C), (∀ x ∈ U, f x ∈ layer c h T j) ∧ Set.InjOn f ↑U ∧
      P.card ≤ U.card ∧
      (∀ x ∈ U, ∀ y ∈ U, G x y → c (f x) (f y) ∈ P ∧ c (f x) (f y) ∉ F) ∧
      ∀ x ∈ U, ∀ y ∈ U, G x y → ∀ z ∈ U, ∀ t ∈ U, G z t →
        c (f x) (f y) = c (f z) (f t) → (x=z ∧ y=t) ∨ (x=t ∧ y=z) := by
  obtain ⟨v,hv⟩ := deep
  induction U using Finset.strongInductionOn generalizing j with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|pos
    · exact ⟨fun _ => v,∅,by simp⟩
    obtain ⟨u,hu,one⟩ := thin U pos
    let L := U.erase u
    have sz : L.card + 1 = U.card := card_erase_add_one hu
    obtain ⟨f,P,loc,inj,sm,paid,distinct⟩ := ih L (erase_ssubset hu) (j+1) (by omega)
    have anchor : ∃ w ∈ layer c h T (j+1), ∀ y ∈ U, G u y → f y = w := by
      by_cases e : ∃ z ∈ U, G u z
      · obtain ⟨z,hz,gz⟩ := e
        refine ⟨f z,loc _ (mem_erase.mpr ⟨fun e => irr u (e ▸ gz),hz⟩),?_⟩
        exact fun y hy gy => congrArg f (one y hy z hz gy gz)
      exact ⟨v,layer_nested c h T (by omega : j+1 ≤ h) hv,
        fun y hy gy => (e ⟨y,hy,gy⟩).elim⟩
    obtain ⟨w,hw,read⟩ := anchor
    obtain ⟨r,hr,new,free⟩ := layer_next hw (L.image f) (P ∪ F)
      (card_image_le.trans (by omega)) ((card_union_le _ _).trans (by omega))
    let g := Function.update f u r
    have gu : g u = r := Function.update_self ..
    have same (x : X) (hx : x ∈ L) : g x = f x :=
      Function.update_of_ne (mem_erase.mp hx).1 _ _
    have old (x : X) (hx : x ∈ U) (ne : x ≠ u) : x ∈ L := mem_erase.mpr ⟨ne,hx⟩
    have sep (x : X) (hx : x ∈ L) : g u ≠ g x := by
      rw [gu,same x hx]
      exact fun e => new (mem_image.mpr ⟨x,hx,e.symm⟩)
    have incident (y : X) (hy : y ∈ U) (gy : G u y) : c (g u) (g y) = c w r := by
      rw [gu,same _ (old _ hy (fun e => irr u (e ▸ gy))),read _ hy gy,sym]
    have classify (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U) (xy : G x y) :
        (x ∈ L ∧ y ∈ L ∧ c (g x) (g y) = c (f x) (f y)) ∨
          ((x = u ∨ y = u) ∧ c (g x) (g y) = c w r) := by
      by_cases p : x = u
      · subst x; exact .inr ⟨.inl rfl,incident _ hy xy⟩
      by_cases q : y = u
      · subst y; exact .inr ⟨.inr rfl,(sym _ _).trans (incident _ hx (und _ _ xy))⟩
      exact .inl ⟨old _ hx p,old _ hy q,by rw [same _ (old _ hx p),same _ (old _ hy q)]⟩
    refine ⟨g,insert (c w r) P,?_,?_,(card_insert_le _ _).trans (by omega),?_,?_⟩
    · intro x hx
      by_cases p : x = u
      · subst x; rwa [gu]
      rw [same _ (old x hx p)]
      exact layer_nested c h T (Nat.le_succ j) (loc _ (old x hx p))
    · intro x hx y hy eq
      by_cases p : x = u
      · subst x
        by_contra! b
        exact sep y (old y hy (Ne.symm b)) eq
      by_cases q : y = u
      · subst y; exact (sep x (old x hx p) eq.symm).elim
      rw [same x (old x hx p),same y (old y hy q)] at eq
      exact inj (old x hx p) (old y hy q) eq
    · intro x hx y hy xy
      rcases classify x hx y hy xy with ⟨a',b',l⟩|⟨_,l⟩
      · rw [l]
        exact ⟨mem_insert_of_mem (paid x a' y b' xy).1,(paid x a' y b' xy).2⟩
      rw [l]
      exact ⟨mem_insert_self ..,fun e => free (mem_union_right _ e)⟩
    intro x hx y hy xy z hz t ht zt eq
    rcases classify x hx y hy xy with ⟨a',b',l⟩|⟨p,l⟩ <;>
      rcases classify z hz t ht zt with ⟨d',e',m⟩|⟨q,m⟩ <;> rw [l,m] at eq
    · exact distinct x a' y b' xy z d' t e' zt eq
    · exact (free (mem_union_left _ (eq ▸ (paid x a' y b' xy).1))).elim
    · exact (free (mem_union_left _ (eq.symm ▸ (paid z d' t e' zt).1))).elim
    rcases p with rfl|rfl <;> rcases q with q|q
    · subst z; exact .inl ⟨rfl,one y hy t ht xy zt⟩
    · subst t; exact .inr ⟨rfl,one y hy z hz xy (und _ _ zt)⟩
    · subst z; exact .inr ⟨one x hx t ht (und _ _ xy) zt,rfl⟩
    · subst t; exact .inl ⟨one x hx z hz (und _ _ xy) (und _ _ zt),rfl⟩

/-- No global host information is needed. All colour counts are internal
to the candidate set, and the forbidden colours can be prescribed there. -/
theorem forest_in_set [Fintype X] {G : X → X → Prop}
    (und : ∀ x y, G x y → G y x) (irr : ∀ x, ¬ G x x)
    (thin : ∀ U : Finset X, U.Nonempty →
      ∃ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G x y → G x z → y = z)
    (sym : ∀ x y, c x y = c y x) (cap : ∀ i, mass c T {i} ≤ 2*(s*s))
    (hh : 3 ≤ h) (size : Fintype.card X + F.card ≤ h)
    (big : 5*h^2*(s+1) < T.card) :
    ∃ f : X → V, (∀ x, f x ∈ T) ∧ Function.Injective f ∧
      (∀ x y, G x y → c (f x) (f y) ∉ F) ∧
      ∀ x y, G x y → ∀ z t, G z t → c (f x) (f y) = c (f z) (f t) →
        (x=z ∧ y=t) ∨ (x=t ∧ y=z) := by
  obtain ⟨m,_,loc,inj,_,safe,uniq⟩ := grow_forest_layers (F := F) und irr thin sym
    (deep_layer sym cap hh big) univ 0 (by simpa using size)
  exact ⟨m,fun x => loc x (mem_univ _),fun _ _ e => inj (mem_univ _) (mem_univ _) e,
    fun x y xy => (safe x (mem_univ _) y (mem_univ _) xy).2,
    fun x y xy z t zt => uniq x (mem_univ _) y (mem_univ _) xy z (mem_univ _) t (mem_univ _) zt⟩

/-- Every indexed forest has a rainbow one-subdivision in a large enough
reservoir. The ambient graph need not supply rich pairs inside it. -/
theorem grove [Fintype W] [Fintype E]
    (sym : ∀ x y, c x y = c y x) (cap : ∀ i, mass c T {i} ≤ 2*(s*s))
    (wood : Wood a b D) (ne : ∀ i, a i ≠ b i)
    (size : Fintype.card W + 3*Fintype.card E + F.card + 3 ≤ h)
    (big : 20*h^2*(s+1) ≤ T.card) :
    ∃ (f : W → V) (g : E → V), (∀ x, f x ∈ T) ∧ Function.Injective f ∧
      Placed c a b f g D ∧ (∀ i ∈ D, g i ∈ T) ∧
      ∀ i ∈ D, ∀ x, End a b i x → c (f x) (g i) ∉ F := by
  have symm : ∀ x y, halfEdges a b D x y → halfEdges a b D y x := by
    rintro (x|i) (y|j) hxy <;> exact hxy
  have irr : ∀ x, ¬ halfEdges a b D x x := by rintro (x|i) hxy <;> exact hxy
  have hh : 3 ≤ h := by omega
  have gain : 5*h^2*(s+1) < 20*h^2*(s+1) := by
    linarith only [show 0 < h^2*(s+1) by positivity]
  obtain ⟨m,inside,mon,safe,uniq⟩ := forest_in_set (F := F) symm irr (half_leaf wood ne) sym
    cap hh (by rw [Fintype.card_sum]; omega) (gain.trans_le big)
  refine ⟨fun x => m (.inl x),fun i => m (.inr i),fun x => inside _,
    fun _ _ e => Sum.inl.inj (mon e),⟨?_,?_,?_⟩,fun _ _ => inside _,?_⟩
  · intro i _ x e; cases mon e
  · exact fun _ _ _ _ e => Sum.inr.inj (mon e)
  · intro i hi j hj x y hx hy e
    rcases uniq (.inl x) (.inr i) ⟨hi,hx⟩ (.inl y) (.inr j) ⟨hj,hy⟩ e with p|p
    · exact ⟨Sum.inr.inj p.2,Sum.inl.inj p.1⟩
    cases p.1
  exact fun i hi x hx => safe (.inl x) (.inr i) ⟨hi,hx⟩

end Rainbow.Routes
