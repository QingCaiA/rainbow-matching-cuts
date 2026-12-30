import Rainbow.Reservoir

/-! Each record is an oriented small-colour edge. We keep the multiplicities
of the two projections throughout the argument. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes.Port
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {m A k d q h : ℕ}
    {T U : Finset (V × V)}

noncomputable def tip (m : ℕ) := 2*(Nat.sqrt m+1)

noncomputable def oriented (c : V → V → C) (S : Finset V) (B : Finset C) (m : ℕ) :=
  sel (pairs c S B) fun r => (nbr c S {c r.1 r.2} r.2).card ≤ tip m

lemma oriented_mass (H : Caps c S B m A) :
    mass c S B ≤ 4*(oriented c S B m).card := by
  let D := pairs c S B
  let O := oriented c S B m
  let W (i : C) := sel S fun y => tip m < (nbr c S {i} y).card
  have size (i) (hi : i ∈ B) : 2*(W i).card^2 ≤ mass c S {i} := by
    have t : (W i).card * tip m ≤ mass c S {i} :=
      (below (W i) _ (fun _ h => (mem_sel.mp h).2.le)).trans
        (total_rows Subset.rfl (fun _ h => (mem_sel.mp h).1) _)
    have g : (W i).card ≤ Nat.sqrt m+1 := by
      apply le_of_not_gt
      intro no
      have a := Nat.lt_succ_sqrt m
      unfold tip at t
      linarith only [Nat.mul_le_mul_right (Nat.sqrt m+1) no.le,t,a,H.small i hi]
    unfold tip at t
    linarith only [Nat.mul_le_mul_left (W i).card g,t]
  have cover : D ⊆ O ∪ (O.image Prod.swap ∪ B.biUnion (fun i => W i ×ˢ W i)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,ne,i⟩ := mem_pairs.mp hxy
    by_cases u : (nbr c S {c x y} y).card ≤ tip m
    · exact mem_union_left _ (mem_sel.mpr ⟨hxy,u⟩)
    apply mem_union_right
    by_cases v : (nbr c S {c x y} x).card ≤ tip m
    · refine mem_union_left _ (mem_image.mpr ⟨(y,x),mem_sel.mpr ⟨?_,?_⟩,rfl⟩)
      · exact mem_pairs.mpr ⟨hy,hx,ne.symm,(H.sym x y) ▸ i⟩
      change (nbr c S {c y x} x).card ≤ tip m
      rwa [H.sym y x]
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,i,mem_product.mpr
      ⟨mem_sel.mpr ⟨hx,not_le.mp v⟩,mem_sel.mpr ⟨hy,not_le.mp u⟩⟩⟩)
  have bd : 2*(B.biUnion (fun i => W i ×ˢ W i)).card ≤ mass c S B := by
    apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
    rw [mass_sum,mul_sum]
    exact sum_le_sum fun i hi => by simpa [sq] using size i hi
  have t := (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _)) _))
  change D.card ≤ 4*O.card
  change 2*_ ≤ D.card at bd
  omega

lemma tip_cost (hm : 1 ≤ m) (hn : S.card^3 ≤ m^4) : S.card * tip m ≤ 4*m^2 := by
  have a : S.card^2 ≤ m^3 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le _)
    rw [← pow_mul,mul_comm 2 3,pow_mul]
    apply (Nat.pow_le_pow_left hn 2).trans
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ hm (by decide)
  have b : Nat.sqrt m + 1 ≤ 2 * Nat.sqrt m := by
    have g : 1 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by simpa using hm)
    omega
  have t : S.card * Nat.sqrt m ≤ m^2 := by
    apply Nat.mul_self_le_mul_self_iff.mp
    rw [← sq, mul_pow]
    exact (Nat.mul_le_mul a (Nat.sqrt_le' m)).trans (by ring_nf; exact le_rfl)
  unfold tip
  linarith only [Nat.mul_le_mul_left S.card b,t]

structure Field (c : V → V → C) (S : Finset V) (B : Finset C) (m A k : ℕ) : Prop where
  caps : Caps c S B m A
  kp : 1 ≤ k
  clip : ∀ x ∈ S, (nbr c S B x).card ≤ k*m
  cap : S.card ≤ A
  fit : A*S.card ≤ m^3
  room : S.card^3 ≤ m^4

noncomputable def batch (c : V → V → C) (f : V × V → V) (T : Finset (V × V)) (x : V) (i : C) :=
  count T fun r => c x (f r) = i

def bounded (S : Finset V) (T : Finset (V × V)) (f : V × V → V) (D : ℕ) :=
  (∀ r ∈ T, f r ∈ S) ∧ ∀ v : V, count T (fun r => f r = v) ≤ D

lemma outside_sum {X Y : Type*} [DecidableEq Y] {L : Finset X} {Z : Finset Y}
    {f : X → Y} {g : Y → ℕ} {D : ℕ} (sub : ∀ x ∈ L, f x ∈ Z)
    (few : ∀ y : Y, count L (fun x => f x = y) ≤ D) :
    ∑ x ∈ L, g (f x) ≤ (∑ y ∈ Z, g y)*D := by
  rw [← sum_fiberwise_of_maps_to sub (fun x => g (f x)),sum_mul]
  apply sum_le_sum
  intro y _
  calc
    _ = ∑ _x ∈ L.filter (fun x => f x = y), g y :=
      sum_congr rfl (fun x hx => congrArg g (mem_filter.mp hx).2)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      apply Nat.mul_le_mul_left
      exact (card_le_card (fun _ h => mem_sel.mpr (mem_filter.mp h))).trans (few y)

lemma fiber {f : V × V → V} {D : ℕ} (u : bounded S T f D) (Z : Finset V) :
    count T (fun r => f r ∈ Z) ≤ Z.card*D :=
  by_label T Z _ f D (fun _ _ a => a) fun i _ =>
    (smaller (fun _ _ h => h.2)).trans (u.2 i)

lemma bounded.sub {f : V × V → V} {D : ℕ} (u : bounded S T f D) (sub : U ⊆ T) :
    bounded S U f D :=
  ⟨fun _ hr => u.1 _ (sub hr),fun v =>
    (card_le_card (fun _ h => mem_sel.mpr ⟨sub (mem_sel.mp h).1,(mem_sel.mp h).2⟩)).trans (u.2 v)⟩

variable (H : Field c S B m A k)
include H

lemma ends (st : T ⊆ oriented c S B m) :
    bounded S T Prod.fst (k*m) ∧ bounded S T Prod.snd (k*m) := by
  have g (r) (hr : r ∈ T) := mem_pairs.mp (mem_sel.mp (st hr)).1
  constructor
  · refine ⟨fun _ hr => (g _ hr).1,fun v => ?_⟩
    by_cases s : v ∈ S
    · apply le_trans _ (H.clip _ s)
      refine card_le_card_of_injOn Prod.snd (fun r hr => ?_) (fun r hr t ht e =>
        Prod.ext ((mem_sel.mp hr).2.trans (mem_sel.mp ht).2.symm) e)
      obtain ⟨u,e⟩ := mem_sel.mp hr
      subst v
      exact mem_nbr.mpr (g _ u).2
    have miss : sel T (fun r => r.1 = v) = ∅ := eq_empty_iff_forall_not_mem.mpr
      (fun r hr => s ((mem_sel.mp hr).2 ▸ (g _ (mem_sel.mp hr).1).1))
    simp [count,miss]
  refine ⟨fun _ hr => (g _ hr).2.1,fun v => ?_⟩
  by_cases s : v ∈ S
  · apply le_trans _ (H.clip _ s)
    refine card_le_card_of_injOn Prod.fst (fun r hr => ?_) (fun r hr t ht e =>
      Prod.ext e ((mem_sel.mp hr).2.trans (mem_sel.mp ht).2.symm))
    obtain ⟨u,e⟩ := mem_sel.mp hr
    subst v
    obtain ⟨a,_,b,h⟩ := g _ u
    exact mem_nbr.mpr ⟨a,b.symm,(H.caps.sym _ _) ▸ h⟩
  have miss : sel T (fun r => r.2 = v) = ∅ := eq_empty_iff_forall_not_mem.mpr
    (fun r hr => s ((mem_sel.mp hr).2 ▸ (g _ (mem_sel.mp hr).1).2.1))
  simp [count,miss]

lemma big_rows {f : V × V → V} (u : bounded S T f (k*m)) (hd : 3*k*m^2 ≤ d)
    (i : C) : count S (fun x => d < batch c f T x i) ≤ A/m+1 := by
  have atv (v) (hv : v ∈ S) :
      count S (fun x => c x v = i) ≤ (nbr c S {i} v).card+1 := by
    apply le_trans _ (card_insert_le v (nbr c S {i} v))
    apply card_le_card
    intro x hx
    obtain ⟨sx,e⟩ := mem_sel.mp hx
    by_cases a : x = v
    · exact mem_insert.mpr (.inl a)
    exact mem_insert.mpr (.inr (mem_nbr.mpr
      ⟨sx,Ne.symm a,mem_singleton.mpr ((H.caps.sym _ _).trans e)⟩))
  let Z := sel S (fun x => d < batch c f T x i)
  have r : Z.card*d ≤ (2*A+S.card)*(k*m) := by
    apply le_trans (below Z _ (fun _ h => (mem_sel.mp h).2.le))
    apply le_trans (sum_le_sum_of_subset (show Z ⊆ S from fun _ h => (mem_sel.mp h).1))
    unfold batch
    rw [swap_count S T (fun x r => c x (f r) = i)]
    apply le_trans (outside_sum (g := fun v => count S (fun x => c x v = i)) u.1 u.2)
    apply Nat.mul_le_mul_right
    apply le_trans (sum_le_sum atv)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mass_rows]
    exact Nat.add_le_add_right (H.caps.all i) _
  have mp := H.caps.pos
  have kp := H.kp
  have hi : A ≤ (A/m+1)*m := by
    have : A < A/m*m+m := Nat.lt_div_mul_add mp
    rw [add_mul,one_mul]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3*k*m^2 by positivity)
  change Z.card * _ ≤ _
  linarith only [r,Nat.mul_le_mul_left Z.card hd,Nat.mul_le_mul_right (k*m) H.cap,
    Nat.mul_le_mul_right (k*m) hi]

lemma fee : S.card*(A/m+1) ≤ 2*m^2 := by
  have t : S.card*(A/m) ≤ m^2 := by
    apply Nat.le_of_mul_le_mul_right _ H.caps.pos
    have l := Nat.mul_le_mul_right S.card (Nat.div_mul_le_self A m)
    linarith only [l,H.fit]
  linarith only [t,H.cap,H.caps.sq]

end Rainbow.Routes.Port
