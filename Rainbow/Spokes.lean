import Rainbow.Grove

/-! A forest together with a rainbow star to all its vertices.
The list at a failed row can be chosen independently of every other row. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {W E V C X : Type*} {a b : E → W} {D : Finset E}
    {c : V → V → C} {l : V → C} {T U : Finset V} {h s : ℕ}

noncomputable def spokeCost (h : ℕ) := h*(10*h+4)+1

private def spokeHalf (a b : E → W) (D : Finset E) (u v : W ⊕ E) : Prop :=
  Sum.elim (fun x => Sum.elim (fun _ => False) (fun i => i ∈ D ∧ End a b i x) v)
    (fun i => Sum.elim (fun x => i ∈ D ∧ End a b i x) (fun _ => False) v) u

private def spokeThin (G : X → X → Prop) :=
  ∀ U : Finset X, U.Nonempty → ∃ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G x y → G x z → y = z

private theorem spokeLeaf [Fintype W] (wood : Wood a b D) (ne : ∀ i, a i ≠ b i) :
    spokeThin (spokeHalf a b D) := by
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

/-- Given labels on the candidate vertices, a surviving row must reach
some vertex with a new label by a new edge, whatever the forbidden list. -/
noncomputable def flexible (c : V → V → C) (l : V → C) (h : ℕ) (U : Finset V) :=
  sel U fun x => ∀ P : Finset C, P.card ≤ 2*h →
    ∃ y ∈ U, x ≠ y ∧ c x y ∉ P ∧ l y ∉ P ∧ c x y ≠ l y

theorem spoke_peel [Fintype C] (sym : ∀ x y, c x y = c y x)
    (cap : ∀ i, mass c T {i} ≤ 2*(s*s))
    (fib : ∀ i, count T (fun y => l y = i) ≤ s)
    (diag : ∀ y ∈ T, (nbr c T {l y} y).card ≤ s)
    (sub : U ⊆ T) (pos : 1 ≤ s) :
    U.card ≤ (flexible c l h U).card + (10*h+4)*s := by
  let B := U \ flexible c l h U
  have bu : B ⊆ U := sdiff_subset
  have bt : B ⊆ T := bu.trans sub
  have fail (x : V) : ∃ P : Finset C, P.card ≤ 2*h ∧
      (x ∈ B → ∀ y ∈ U, x ≠ y → c x y ∉ P → l y ∈ P ∨ c x y = l y) := by
    by_cases v : x ∈ B
    · have deny : ¬ ∀ P : Finset C, P.card ≤ 2*h →
          ∃ y ∈ U, x ≠ y ∧ c x y ∉ P ∧ l y ∉ P ∧ c x y ≠ l y :=
        fun k => (mem_sdiff.mp v).2 (mem_sel.mpr ⟨bu v,k⟩)
      push_neg at deny
      obtain ⟨P,p,w⟩ := deny
      exact ⟨P,p,fun _ y hy xy u => or_iff_not_imp_left.mpr (w y hy xy u)⟩
    exact ⟨∅,by simp,fun p => (v p).elim⟩
  choose D spec using fail
  let R (x y : V) := x ≠ y ∧ c x y ∈ (univ : Finset C) ∧ c x y ∈ D x ∧ c x y ∈ D y
  let A (x y : V) := l y ∈ D x
  let Q (x y : V) := x ≠ y ∧ c x y = l x
  have paid : (∑ x ∈ B, count B (R x)) ≤ 3*B.card*(2*h)*s :=
    both bt D (fun i _ => cap i) (fun x _ => (spec x).1) le_rfl
  have lost : (∑ x ∈ B, count B (A x)) ≤ B.card*(2*h*s) := by
    apply times
    intro x _
    apply le_trans _ (Nat.mul_le_mul_right s (spec x).1)
    apply by_label B (D x) (A x) l s (fun _ _ m => m)
    intro i _
    apply le_trans _ (fib i)
    exact card_le_card fun y hy => mem_sel.mpr ⟨bt (mem_sel.mp hy).1,(mem_sel.mp hy).2.2⟩
  have col : (∑ x ∈ B, count B (Q x)) ≤ B.card*s := by
    apply times
    intro x hx
    apply le_trans _ (diag x (bt hx))
    apply card_le_card
    intro y hy
    obtain ⟨u,v,e⟩ := mem_sel.mp hy
    exact mem_nbr.mpr ⟨bt u,v,mem_singleton.mpr e⟩
  have charge (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B)
      (ne : x ≠ y) (p : ¬ A x y) (q : ¬ Q y x) : c x y ∈ D x := by
    by_contra missed
    rcases (spec x).2 hx y (bu hy) ne missed with e|e
    · exact p e
    exact q ⟨ne.symm,(sym y x).trans e⟩
  have row (x : V) (hx : x ∈ B) :
      B.card ≤ 1 + (count B (R x) + (count B (A x) +
        (count B (fun y => A y x) + (count B (Q x) + count B (fun y => Q y x))))) := by
    rw [← card_singleton x]
    apply le_trans _ (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (card_union_le _ _) _) _) _) _)
    apply le_trans _ (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (card_union_le _ _) _) _) _)
    apply le_trans _ (Nat.add_le_add_left (Nat.add_le_add_left (card_union_le _ _) _) _)
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    simp only [mem_union,mem_sel,mem_singleton,hy,true_and]
    by_cases e : y = x
    · exact .inl e
    by_cases u : A x y
    · exact .inr (.inr (.inl u))
    by_cases v : A y x
    · exact .inr (.inr (.inr (.inl v)))
    by_cases w : Q x y
    · exact .inr (.inr (.inr (.inr (.inl w))))
    by_cases t : Q y x
    · exact .inr (.inr (.inr (.inr (.inr t))))
    exact .inr (.inl ⟨Ne.symm e,mem_univ _,charge x hx y hy (Ne.symm e) u t,
      (sym y x) ▸ charge y hy x hx e v w⟩)
  have result : B.card ≤ (10*h+4)*s := by
    by_cases empty : B.card = 0
    · omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero empty)
    have k := below B _ row
    simp only [sum_add_distrib,sum_const,smul_eq_mul] at k
    rw [← swap_count B B A,← swap_count B B Q] at k
    linarith only [k,paid,lost,col,Nat.mul_le_mul_left B.card pos,Nat.zero_le B.card]
  have rel := card_le_card_sdiff_add_card (s := U) (t := flexible c l h U)
  change U.card ≤ B.card + _ at rel
  omega

private noncomputable def levels (c : V → V → C) (l : V → C) (h : ℕ) (T : Finset V) : ℕ → Finset V :=
  Nat.rec (motive := fun _ => Finset V) T (fun _ A => flexible c l h A)

omit [DecidableEq V] [DecidableEq C] in
private theorem nest (c : V → V → C) (l : V → C) (h : ℕ) (T : Finset V) :
    Antitone (levels c l h T) :=
  antitone_nat_of_succ_le fun _ => filter_subset _ _

private theorem supply [Fintype C] (sym : ∀ x y, c x y = c y x)
    (cap : ∀ i, mass c T {i} ≤ 2*(s*s))
    (fib : ∀ i, count T (fun y => l y = i) ≤ s)
    (diag : ∀ y ∈ T, (nbr c T {l y} y).card ≤ s)
    (big : spokeCost h * s ≤ T.card) (pos : 1 ≤ s) :
    (levels c l h T h).Nonempty := by
  have upper (j : ℕ) : T.card ≤ (levels c l h T j).card + j*((10*h+4)*s) := by
    induction j with
    | zero => simp [levels]
    | succ j ih =>
      have sub : levels c l h T j ⊆ T := nest c l h T (Nat.zero_le j)
      have loss := spoke_peel (h := h) sym cap fib diag sub pos
      change (levels c l h T j).card ≤ (levels c l h T (j+1)).card + _ at loss
      rw [Nat.succ_mul]
      omega
  apply card_pos.mp
  have lo := upper h
  unfold spokeCost at big
  linarith only [big,pos,lo]

/- Keep the already paid edge colours disjoint from all vertex labels.
A new isolated vertex can use a dummy edge at a deepest-level anchor. -/
omit [DecidableEq V] in
private theorem grow_spokes {F : Finset C} {G : X → X → Prop} {lab : V → C}
    (und : ∀ x y, G x y → G y x) (irr : ∀ x, ¬ G x x) (thin : spokeThin G)
    (sym : ∀ x y, c x y = c y x) (deep : (levels c lab h T h).Nonempty)
    (U : Finset X) (j : ℕ) (room : j + U.card + F.card ≤ h) :
    ∃ (f : X → V) (P : Finset C), (∀ x ∈ U, f x ∈ levels c lab h T j) ∧
      Set.InjOn (fun x => lab (f x)) ↑U ∧ P.card ≤ U.card ∧
      (∀ x ∈ U, lab (f x) ∉ F) ∧
      (∀ x ∈ U, ∀ y ∈ U, G x y → c (f x) (f y) ∉ F) ∧
      (∀ x ∈ U, lab (f x) ∉ P) ∧
      (∀ x ∈ U, ∀ y ∈ U, G x y → c (f x) (f y) ∈ P) ∧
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
    obtain ⟨f,P,loc,inj,sm,avoid,clear,safe,paid,distinct⟩ := ih L (erase_ssubset hu) (j+1) (by omega)
    have anchor : ∃ w ∈ levels c lab h T (j+1), ∀ y ∈ U, G u y → f y = w := by
      by_cases e : ∃ z ∈ U, G u z
      · obtain ⟨z,hz,gz⟩ := e
        refine ⟨f z,loc _ (mem_erase.mpr ⟨fun e => irr u (e ▸ gz),hz⟩),?_⟩
        exact fun y hy gy => congrArg f (one y hy z hz gy gz)
      exact ⟨v,nest c lab h T (by omega : j+1 ≤ h) hv,
        fun y hy gy => (e ⟨y,hy,gy⟩).elim⟩
    obtain ⟨w,hw,read⟩ := anchor
    let Q := L.image (fun x => lab (f x))
    have few : ((P ∪ Q) ∪ F).card ≤ 2*h := by
      have z := card_union_le P Q
      have : Q.card ≤ L.card := card_image_le
      exact (card_union_le _ _).trans (by omega)
    have use : w ∈ flexible c lab h (levels c lab h T j) := hw
    obtain ⟨r,hr,_,free',new',diff⟩ := (mem_sel.mp use).2 ((P ∪ Q) ∪ F) few
    have free : c w r ∉ P ∪ Q := fun e => free' (mem_union_left _ e)
    have new : lab r ∉ P ∪ Q := fun e => new' (mem_union_left _ e)
    let g := Function.update f u r
    have gu : g u = r := Function.update_self ..
    have same (x : X) (hx : x ∈ L) : g x = f x :=
      Function.update_of_ne (mem_erase.mp hx).1 _ _
    have old (x : X) (hx : x ∈ U) (ne : x ≠ u) : x ∈ L := mem_erase.mpr ⟨ne,hx⟩
    have sep (x : X) (hx : x ∈ L) : lab (g u) ≠ lab (g x) := by
      rw [gu,same x hx]
      exact fun e => new (mem_union_right _ (mem_image.mpr ⟨x,hx,e.symm⟩))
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
    refine ⟨g,insert (c w r) P,?_,?_,(card_insert_le _ _).trans (by omega),?_,?_,?_,?_,?_⟩
    · intro x hx
      by_cases p : x = u
      · subst x; rwa [gu]
      rw [same _ (old x hx p)]
      exact nest c lab h T (Nat.le_succ j) (loc _ (old x hx p))
    · intro x hx y hy eq
      by_cases p : x = u
      · subst x
        by_contra! b
        exact sep y (old y hy (Ne.symm b)) eq
      by_cases q : y = u
      · subst y; exact (sep x (old x hx p) eq.symm).elim
      change lab (g x) = lab (g y) at eq
      rw [same x (old x hx p),same y (old y hy q)] at eq
      exact inj (old x hx p) (old y hy q) eq
    · intro x hx
      by_cases p : x = u
      · subst x; rw [gu]; exact fun e => new' (mem_union_right _ e)
      rw [same _ (old x hx p)]
      exact avoid x (old x hx p)
    · intro x hx y hy xy
      rcases classify x hx y hy xy with ⟨a',b',l⟩|⟨_,l⟩
      · rw [l]; exact clear x a' y b' xy
      rw [l]; exact fun e => free' (mem_union_right _ e)
    · intro x hx e
      by_cases p : x = u
      · subst x
        rw [gu] at e
        rcases mem_insert.mp e with a'|a'
        · exact diff a'.symm
        exact new (mem_union_left _ a')
      have xl := old _ hx p
      rw [same x xl] at e
      rcases mem_insert.mp e with a'|a'
      · exact free (mem_union_right _ (mem_image.mpr ⟨x,xl,a'⟩))
      exact safe x xl a'
    · intro x hx y hy xy
      rcases classify x hx y hy xy with ⟨a',b',l⟩|⟨_,l⟩
      · rw [l]; exact mem_insert_of_mem (paid x a' y b' xy)
      rw [l]; exact mem_insert_self ..
    intro x hx y hy xy z hz t ht zt eq
    rcases classify x hx y hy xy with ⟨a',b',l⟩|⟨p,l⟩ <;>
      rcases classify z hz t ht zt with ⟨d',e',m⟩|⟨q,m⟩ <;> rw [l,m] at eq
    · exact distinct x a' y b' xy z d' t e' zt eq
    · exact (free (mem_union_left _ (eq ▸ (paid x a' y b' xy)))).elim
    · exact (free (mem_union_left _ (eq.symm ▸ (paid z d' t e' zt)))).elim
    rcases p with rfl|rfl <;> rcases q with q|q
    · subst z; exact .inl ⟨rfl,one y hy t ht xy zt⟩
    · subst t; exact .inr ⟨rfl,one y hy z hz xy (und _ _ zt)⟩
    · subst z; exact .inr ⟨one x hx t ht (und _ _ xy) zt,rfl⟩
    · subst t; exact .inl ⟨one x hx z hz (und _ _ xy) (und _ _ zt),rfl⟩

/-- Embed a forest with distinct prescribed vertex labels and distinct
edge colours, with the two images disjoint. Only the fibres and the
incidences matching the label of their own endpoint need the smaller cap. -/
theorem labelled_forest {F : Finset C} [Fintype X] [Fintype C] {G : X → X → Prop}
    (und : ∀ x y, G x y → G y x) (irr : ∀ x, ¬ G x x)
    (thin : ∀ U : Finset X, U.Nonempty →
      ∃ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G x y → G x z → y = z)
    (sym : ∀ x y, c x y = c y x)
    (cap : ∀ i, mass c T {i} ≤ 2*(s*s))
    (fib : ∀ i, count T (fun y => l y = i) ≤ s)
    (diag : ∀ y ∈ T, (nbr c T {l y} y).card ≤ s)
    (size : Fintype.card X + F.card ≤ h) (big : spokeCost h * s ≤ T.card) (pos : 1 ≤ s) :
    ∃ f : X → V, (∀ x, f x ∈ T) ∧ Function.Injective f ∧
      Function.Injective (fun x => l (f x)) ∧
      (∀ x, l (f x) ∉ F) ∧ (∀ x y, G x y → c (f x) (f y) ∉ F) ∧
      (∀ x y, G x y → ∀ z, c (f x) (f y) ≠ l (f z)) ∧
      ∀ x y, G x y → ∀ z t, G z t → c (f x) (f y) = c (f z) (f t) →
        (x=z ∧ y=t) ∨ (x=t ∧ y=z) := by
  obtain ⟨f,P,loc,inj,_,avoid,clear,free,paid,uniq⟩ := grow_spokes (F := F) und irr thin sym
    (supply sym cap fib diag big pos) univ 0 (by simpa using size)
  have mono : Function.Injective (fun x => l (f x)) :=
    fun _ _ e => inj (mem_univ _) (mem_univ _) e
  refine ⟨f,fun x => loc x (mem_univ _),fun _ _ e => mono (congrArg l e),mono,
    fun x => avoid x (mem_univ _),fun x y => clear x (mem_univ _) y (mem_univ _),?_,
    fun x y xy z t zt => uniq x (mem_univ _) y (mem_univ _) xy z (mem_univ _) t (mem_univ _) zt⟩
  exact fun x y xy z e => free z (mem_univ _) (e ▸ paid x (mem_univ _) y (mem_univ _) xy)

/-- Reserve an additional star while placing a subdivided forest.
The centre is prescribed before the embedding. -/
theorem spoke_grove {F : Finset C} [Fintype W] [Fintype E] [Fintype C] {z : V}
    (sym : ∀ x y, c x y = c y x) (cap : ∀ i, mass c T {i} ≤ 2*(s*s))
    (slope : ∀ x ∈ T, mass c (insert z T) {c z x} ≤ 2*s) (out : z ∉ T)
    (wood : Wood a b D) (ne : ∀ i, a i ≠ b i)
    (size : Fintype.card W + 3*Fintype.card E + F.card + 3 ≤ h)
    (big : spokeCost h * s ≤ T.card) (pos : 1 ≤ s) :
    ∃ (f : W → V) (g : E → V), (∀ x, f x ∈ T) ∧ Function.Injective f ∧
      Placed c a b f g D ∧ (∀ i ∈ D, g i ∈ T) ∧
      (∀ x, c z (f x) ∉ F) ∧ (∀ i ∈ D, ∀ x, End a b i x → c (f x) (g i) ∉ F) ∧
      Function.Injective (fun x => c z (f x)) ∧
      ∀ i ∈ D, ∀ x, End a b i x → ∀ y, c (f x) (g i) ≠ c z (f y) := by
  have symm : ∀ x y, spokeHalf a b D x y → spokeHalf a b D y x := by
    rintro (x|i) (y|j) hxy <;> exact hxy
  have irr : ∀ x, ¬ spokeHalf a b D x x := by rintro (x|i) hxy <;> exact hxy
  have fib (i : C) : count T (fun y => c z y = i) ≤ s := by
    by_cases ex : ∃ y ∈ T, c z y = i
    · obtain ⟨y,hy,rfl⟩ := ex
      apply le_trans _ (degree_bound sym (mem_insert_self z T) (slope y hy))
      apply card_le_card
      intro x hx
      obtain ⟨tx,e⟩ := mem_sel.mp hx
      exact mem_nbr.mpr ⟨mem_insert_of_mem tx,fun eq => out (eq.symm ▸ tx),mem_singleton.mpr e⟩
    have emp : sel T (fun y => c z y = i) = ∅ := by
      ext y
      simp only [mem_sel,Finset.not_mem_empty,iff_false]
      exact fun hy => ex ⟨y,hy⟩
    simp [count,emp]
  have diag (y : V) (hy : y ∈ T) : (nbr c T {c z y} y).card ≤ s :=
    degree_bound sym hy ((mass_mono (subset_insert z T) (Subset.refl _)).trans (slope y hy))
  obtain ⟨m,inside,mon,lab,avoid,clear,safe,uniq⟩ := labelled_forest (F := F) symm irr (spokeLeaf wood ne) sym
    cap fib diag (by rw [Fintype.card_sum]; omega) big pos
  refine ⟨fun x => m (.inl x),fun i => m (.inr i),fun x => inside _,
    fun _ _ e => Sum.inl.inj (mon e),⟨?_,?_,?_⟩,fun _ _ => inside _,
    fun _ => avoid _,fun i hi x hx => clear (.inl x) (.inr i) ⟨hi,hx⟩,
    fun _ _ e => Sum.inl.inj (lab e),?_⟩
  · intro i _ x e; cases mon e
  · exact fun _ _ _ _ e => Sum.inr.inj (mon e)
  · intro i hi j hj x y hx hy e
    rcases uniq (.inl x) (.inr i) ⟨hi,hx⟩ (.inl y) (.inr j) ⟨hj,hy⟩ e with p|p
    · exact ⟨Sum.inr.inj p.2,Sum.inl.inj p.1⟩
    cases p.1
  exact fun i hi x hx y => safe (.inl x) (.inr i) ⟨hi,hx⟩ (.inl y)

end Rainbow.Routes
