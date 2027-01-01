import Rainbow.Holes

/-! A common neighbourhood on the large side of a dense rectangle. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical

variable {X Y V C : Type*} {p m t r b q A h : ℕ}

/-- An incidence test, allowing arbitrary row losses. The two ground sets
need not live in the same type. Only the sum of the surviving degrees matters. -/
theorem common_pool {U : Finset X} {T : Finset Y} {E : X → Y → Prop}
    (test : T.card * (p+r) * r^p + U.card * (U.card^p * t) <
      (∑ x ∈ U, count T (E x)) * r^p) :
    ∃ I ⊆ U, I.card = p ∧ t < count T (fun y => ∀ x ∈ I, E x y) := by
  by_contra! no
  have bad : Narrow (fun y x => E x y) T U p t := no
  have sum := moment bad
  let d (y : Y) := count U (fun x => E x y)
  have each (y : Y) (_hy : y ∈ T) :
      d y * r^p ≤ (p+r) * r^p + U.card * (d y - p)^p := by
    rcases le_or_gt (d y) (p+r) with z|z
    · exact (Nat.mul_le_mul_right _ z).trans (Nat.le_add_right ..)
    have cap : d y ≤ U.card := card_le_card (filter_subset ..)
    exact (Nat.mul_le_mul cap (Nat.pow_le_pow_left (by omega : r ≤ d y - p) _)).trans
      (Nat.le_add_left ..)
  apply not_le_of_gt test
  rw [swap_count U T E, sum_mul]
  apply (sum_le_sum each).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ sum) _

noncomputable def rowsNeeded (q p : ℕ) := 16 * width q * (p+1)
noncomputable def expansion (q p : ℕ) := 4 * (16 * width q)^p

/-- Fixed row count, a linear common pool even at the smallest scale. -/
theorem dense_pool {U : Finset X} {T : Finset Y} {E : X → Y → Prop}
    {a : ℕ} (rows : U.card = rowsNeeded q p)
    (size : T.card ≤ 2 * width q * a)
    (deg : ∀ x ∈ U, a < 2 * count T (E x))
    (room : expansion q p * t ≤ a) :
    ∃ I ⊆ U, I.card = p ∧ t < count T (fun y => ∀ x ∈ I, E x y) := by
  let r := p+1
  have pos : 0 < U.card := by rw [rows]; unfold rowsNeeded width; positivity
  have lb : U.card * (a+1) ≤ 2 * ∑ x ∈ U, count T (E x) := by
    rw [mul_sum]
    exact below U _ deg
  have first : 4 * (T.card * (p+r)) ≤ U.card * a := by
    rw [rows]
    unfold rowsNeeded r
    calc
      _ ≤ 4 * ((2*width q*a) * (p+(p+1))) := by gcongr
      _ ≤ _ := by linarith only [Nat.zero_le (width q*a)]
  have second : 4 * (U.card^p*t) ≤ a * r^p := by
    rw [rows,rowsNeeded,mul_pow]
    unfold expansion at room
    unfold r
    linarith only [Nat.mul_le_mul_right ((p+1)^p) room]
  apply common_pool (r := r)
  have extra := Nat.mul_pos pos (show 0 < r^p by unfold r; positivity)
  linarith only [Nat.mul_le_mul_right (r^p) first, Nat.mul_le_mul_left U.card second,
    Nat.mul_le_mul_right (r^p) lb,extra]

variable [DecidableEq V] [DecidableEq C] {S : Finset V} {c : V → V → C}
  {B : Finset C} {R D Z : V → V → Prop}

/-- The row exclusions are paid just once. The pair exclusions may concentrate. -/
theorem reservoir [Fintype C] (H : Caps c S B b A) (P : Outside c S q R)
    (diag : ∀ x, ¬ R x x)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (few : h ≤ b) (fit : h*S.card ≤ b^2)
    (excess : factor q*b^2 < mass c S B) (loss : 2*volume S D ≤ b^2)
    (J : Finset V) (enough : rowsNeeded q p + J.card ≤ h+1)
    (depth : expansion q p*t ≤ b) :
    ∃ I ⊆ S, I.card = p ∧ Disjoint I J ∧ ∃ T ⊆ S, t < T.card ∧ Disjoint I T ∧
      ∀ x ∈ I, ∀ y ∈ T, R x y ∧ ¬ D x y := by
  let d (x : V) := 2*count S (D x)
  have bd : ∑ x ∈ S, d x ≤ b^2 := by unfold d; rw [← mul_sum]; exact loss
  have fail : ¬ Control R S q b h d :=
    fun thin => not_le_of_gt excess (bounded_mass H (F := ∅) ⟨by simp [mass,pairs],fun i _ => H.all i⟩ P diag thin bd few fit cap size room)
  unfold Control at fail
  push_neg at fail
  obtain ⟨T,sub,a,ab,hi,large⟩ := fail
  let U := sel S (fun x => d x ≤ a ∧ a < count T (R x))
  change h < U.card at large
  have many : rowsNeeded q p ≤ (U \ J).card := by
    have := card_le_card_sdiff_add_card (s := U) (t := J)
    omega
  obtain ⟨W,sw,hw⟩ := exists_subset_card_eq many
  let E (x y : V) := R x y ∧ ¬ D x y
  have deg (x : V) (hx : x ∈ W) : a < 2*count T (E x) := by
    obtain ⟨_,u,v⟩ := mem_sel.mp (mem_sdiff.mp (sw hx)).1
    have bnd : count T (R x) ≤ count T (E x) + count S (D x) := by
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro y hy
      obtain ⟨ty,ry⟩ := mem_sel.mp hy
      by_cases e : D x y
      · exact mem_union_right _ (mem_sel.mpr ⟨sub ty,e⟩)
      exact mem_union_left _ (mem_sel.mpr ⟨ty,ry,e⟩)
    unfold d at u
    omega
  obtain ⟨I,si,ci,grow⟩ := dense_pool hw hi deg (depth.trans ab)
  refine ⟨I,fun _ z => (mem_sel.mp (mem_sdiff.mp (sw (si z))).1).1,ci,
    disjoint_left.mpr (fun _ z => (mem_sdiff.mp (sw (si z))).2),
    _,fun _ z => sub (mem_sel.mp z).1,grow,?_,fun x u _ v => (mem_sel.mp v).2 x u⟩
  exact disjoint_left.mpr fun x z v => diag x ((mem_sel.mp v).2 x z).1

/-- A common pool after deleting host edges, ordered pairs and row candidates. -/
theorem live_reservoir [Fintype C] (H : Caps c S B b A)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (few : h ≤ b) (fit : h*S.card ≤ b^2)
    (excess : factor (q+1)*b^2 + 2*A < mass c S B)
    (sym : ∀ x y, Z x y ↔ Z y x) (cut : volume S Z ≤ 2*A)
    (loss : 2*volume S D ≤ b^2)
    (J : Finset V) (enough : rowsNeeded (q+1) p + J.card ≤ h+1)
    (depth : expansion (q+1) p*t ≤ b) :
    ∃ I ⊆ S, I.card = p ∧ Disjoint I J ∧ ∃ T ⊆ S, t < T.card ∧ Disjoint I T ∧
      ∀ x ∈ I, ∀ y ∈ T, Available c Z q x y ∧ ¬ D x y := by
  obtain ⟨P⟩ := off_rich (masked c Z) S (q+1)
  have := masked_loss c Z S B
  obtain ⟨I,si,ci,dj,T,st,ct,dt,good⟩ := reservoir (masked_caps H sym cut) P
    (fun _ z => distinct z rfl) cap size room few fit (by omega) loss J enough depth
  exact ⟨I,si,ci,dj,T,st,ct,dt,fun x u y v => ⟨survives (good x u y v).1,(good x u y v).2⟩⟩

end Rainbow.Routes

