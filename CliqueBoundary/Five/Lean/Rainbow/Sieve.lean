import Rainbow.Records
/-! Count over labelled records before taking either projection. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes.Port
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {m A k d q h : ℕ}
    {T U : Finset (V × V)}

lemma csub {X : Type*} {A B : Finset X} {p q : X → Prop} (s : A ⊆ B)
    (i : ∀ x ∈ A, p x → q x) : count A p ≤ count B q :=
  card_le_card fun x h => mem_sel.mpr ⟨s (mem_sel.mp h).1,i x (mem_sel.mp h).1 (mem_sel.mp h).2⟩

lemma rec_mem (st : T ⊆ oriented c S B m) {r} (hr : r ∈ T) :
    r.1 ∈ S ∧ r.2 ∈ S ∧ r.1 ≠ r.2 ∧ c r.1 r.2 ∈ B :=
  mem_pairs.mp (mem_sel.mp (st hr)).1

lemma by_second (st : T ⊆ oriented c S B m) (p : V → V → Prop) (b : ℕ)
    (bd : ∀ y ∈ S, count S (fun x => p x y) ≤ b) :
    count T (fun r => p r.1 r.2) ≤ S.card*b := by
  let F (y : V) := (sel S fun x => p x y).image (fun x => (x,y))
  have sub : sel T (fun r => p r.1 r.2) ⊆ S.biUnion F := by
    rintro ⟨x,y⟩ h
    obtain ⟨r,l⟩ := mem_sel.mp h
    have g := rec_mem st r
    exact mem_biUnion.mpr ⟨y,g.2.1,mem_image.mpr ⟨x,mem_sel.mpr ⟨g.1,l⟩,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (times S _ (fun y hy => card_image_le.trans (bd y hy))))

lemma swept (H : Field c S B m A k) (st : T ⊆ oriented c S B m)
    {f : V × V → V} (u : bounded S T f (k*m))
    (hd : 3*k*m^2 ≤ d) (L : V → Finset C) (ll : ∀ y ∈ S, (L y).card ≤ q) :
    count T (fun r => c r.1 r.2 ∈ L r.2 ∨
      ∃ i ∈ L r.2, d < batch c f T r.1 i) ≤ 7*q*m^2 := by
  let p (x y : V) := (c x y ∈ L y ∧ (nbr c S {c x y} y).card ≤ tip m) ∨
    ∃ i ∈ L y, d < batch c f T x i
  have one (y) (hy : y ∈ S) : count S (fun x => p x y) ≤ q*(tip m+1+(A/m+1)) := by
    let Z (i : C) := sel S fun x => (c x y = i ∧ (nbr c S {i} y).card ≤ tip m) ∨
      d < batch c f T x i
    have sub : sel S (fun x => p x y) ⊆ (L y).biUnion Z := by
      intro x hx
      obtain ⟨sx,⟨i,l⟩|⟨i,h,g⟩⟩ := mem_sel.mp hx
      · exact mem_biUnion.mpr ⟨_,i,mem_sel.mpr ⟨sx,.inl ⟨rfl,l⟩⟩⟩
      exact mem_biUnion.mpr ⟨_,h,mem_sel.mpr ⟨sx,.inr g⟩⟩
    apply le_trans (card_le_card sub)
    apply le_trans card_biUnion_le
    apply le_trans _ (Nat.mul_le_mul_right _ (ll y hy))
    apply times
    intro i _
    let Y := sel S fun x => c x y = i ∧ (nbr c S {i} y).card ≤ tip m
    have yz : Y.card ≤ tip m + 1 := by
      by_cases small : (nbr c S {i} y).card ≤ tip m
      · apply le_trans _ (Nat.add_le_add_right small 1)
        apply le_trans _ (card_insert_le y (nbr c S {i} y))
        apply card_le_card
        intro x hx
        obtain ⟨sx,e,_⟩ := mem_sel.mp hx
        by_cases a : x = y
        · exact mem_insert.mpr (.inl a)
        exact mem_insert.mpr (.inr (mem_nbr.mpr
          ⟨sx,Ne.symm a,mem_singleton.mpr ((H.caps.sym _ _).trans e)⟩))
      have z : Y = ∅ := eq_empty_iff_forall_not_mem.mpr fun x hx => small (mem_sel.mp hx).2.2
      simp [z]
    apply le_trans _ (Nat.add_le_add yz (big_rows H u hd i))
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro x hx
    obtain ⟨sx,a|a⟩ := mem_sel.mp hx
    · exact mem_union_left _ (mem_sel.mpr ⟨sx,a⟩)
    exact mem_union_right _ (mem_sel.mpr ⟨sx,a⟩)
  apply le_trans _ ((by_second st p _ one).trans ?_)
  · apply smaller
    rintro r hr (a|a)
    · exact .inl ⟨a,(mem_sel.mp (st hr)).2⟩
    exact .inr a
  linarith only [Nat.mul_le_mul_left q (tip_cost H.caps.pos H.room),
    Nat.mul_le_mul_left q (fee H),Nat.mul_le_mul_left q (H.cap.trans H.caps.sq)]

def high (c : V → V → C) (T : Finset (V × V)) (f : V × V → V) (d : ℕ) (x : V) :=
  ∃ i, 4*d < batch c f T x i

noncomputable def reach (c : V → V → C) (q : ℕ) (T : Finset (V × V)) (f : V × V → V) (y : V) :=
  count T fun z => Rich c q y (f z)

theorem sieve (H : Field c S B m A k) (st : T ⊆ oriented c S B m)
    {f : V × V → V} (u : bounded S T f (k*m))
    (hd : 3*k*m^2 ≤ d) (P : Outside c S q (Rich c q)) :
    count T (fun r => high c T f d r.1 ∧ reach c q T f r.2 ≤ d) * d ≤
      T.card * (7*q*m^2) := by
  let X := sel T (fun r => high c T f d r.1 ∧ reach c q T f r.2 ≤ d)
  let hit (r z : V × V) := c r.1 r.2 ∈ P.L r.2 (f z) ∨
    ∃ i ∈ P.L r.2 (f z), d < batch c f T r.1 i
  have lower (r) (hr : r ∈ X) : d ≤ count T (hit r) := by
    obtain ⟨tr,⟨i,hi⟩,poor⟩ := mem_sel.mp hr
    obtain ⟨sx,sy,ne,col⟩ := rec_mem st tr
    have few : count T (fun z => r.1 = f z ∨ r.2 = f z) ≤ 2*(k*m) := by
      rw [two_mul]
      apply le_trans _ (Nat.add_le_add (u.2 r.1) (u.2 r.2))
      apply le_trans _ (card_union_le ..)
      exact card_le_card fun z hz => mem_union.mpr ((mem_sel.mp hz).2.imp
        (fun e => mem_sel.mpr ⟨(mem_sel.mp hz).1,e.symm⟩)
        (fun e => mem_sel.mpr ⟨(mem_sel.mp hz).1,e.symm⟩))
    have ex : i ≠ c r.1 r.2 := by
      intro eq
      have b := degree_bound H.caps.sym sx (H.caps.small i (eq.symm ▸ col))
      have z : batch c f T r.1 i ≤ k*m + m*(k*m) := by
        apply le_trans _ (Nat.add_le_add (u.2 r.1)
          ((fiber u (nbr c S {i} r.1)).trans (Nat.mul_le_mul_right _ b)))
        apply le_trans _ (card_union_le ..)
        apply card_le_card
        intro z hz
        obtain ⟨tz,a⟩ := mem_sel.mp hz
        by_cases l : r.1 = f z
        · exact mem_union_left _ (mem_sel.mpr ⟨tz,l.symm⟩)
        exact mem_union_right _ (mem_sel.mpr ⟨tz,mem_nbr.mpr ⟨u.1 z tz,l,mem_singleton.mpr a⟩⟩)
      linarith only [z,hi,hd,Nat.mul_le_mul_left k (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) m)]
    have cov : batch c f T r.1 i ≤ (2*(k*m) + d) + count T (hit r) := by
      apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add few poor) _)
      unfold reach
      apply le_trans _ (Nat.add_le_add_right (card_union_le ..) _)
      apply le_trans _ (card_union_le ..)
      apply card_le_card
      intro z hz
      obtain ⟨tz,e⟩ := mem_sel.mp hz
      by_cases a : r.1 = f z ∨ r.2 = f z
      · exact mem_union_left _ (mem_union_left _ (mem_sel.mpr ⟨tz,a⟩))
      by_cases rich : Rich c q r.2 (f z)
      · exact mem_union_left _ (mem_union_right _ (mem_sel.mpr ⟨tz,rich⟩))
      have g := P.hit r.2 sy (f z) (u.1 _ tz) rich r.1 sx ne.symm
        (fun h => a (.inl h.symm))
      rw [H.caps.sym r.2,H.caps.sym (f z),e] at g
      exact mem_union_right _ (mem_sel.mpr ⟨tz,(g.resolve_left (Ne.symm ex)).imp_right
        (fun h => ⟨i,h,by omega⟩)⟩)
    linarith only [hi,cov,hd,Nat.mul_le_mul_left k (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) m)]
  apply le_trans (below X _ lower)
  rw [swap_count X T hit]
  apply times
  intro z hz
  exact (csub (show X ⊆ T from fun _ h => (mem_sel.mp h).1) (fun _ _ h => h)).trans
    (swept H st u hd (fun y => P.L y (f z)) (fun y hy => P.size y hy _ (u.1 z hz)))

end Rainbow.Routes.Port
