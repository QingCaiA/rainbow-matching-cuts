import Rainbow.RecordPool
import Rainbow.Shielded
/-! Lift the host colouring to records. Diagonal entries of the original
matrix may occur between distinct records. They are counted here. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes.Port
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {m A k d q h : ℕ}
    {T U : Finset (V × V)}

noncomputable def tint (c : V → V → C) (r s : V × V) := c r.1 s.1
noncomputable def mark (c : V → V → C) (r : V × V) := c r.1 r.2

variable {I : Finset V} {g : ℕ}
    (H : Field c S B m A k) (R : Pool c S B m k q g d T I)
include H R

lemma bounds : 1 ≤ d ∧ k*m ≤ d ∧ m^2 ≤ d ∧ m ≤ d := by
  have a := H.kp
  have b := H.caps.pos
  have v : m ≤ k*m := Nat.le_mul_of_pos_left _ a
  have l := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (k*m)).trans R.mult
  exact ⟨b.trans (v.trans l),l,(Nat.pow_le_pow_left v _).trans R.mult,v.trans l⟩

lemma lifted (i : C) :
    mass (tint c) T {i} ≤ 2*((2*d)*(2*d)) := by
  have t := (ends H R.sub).1
  have b (x) (hx : x ∈ S) : count S (fun z => c x z = i) ≤ (nbr c S {i} x).card+1 := by
    apply le_trans _ (card_insert_le x (nbr c S {i} x))
    apply card_le_card
    intro z hz
    obtain ⟨u,v⟩ := mem_sel.mp hz
    by_cases a : x = z
    · exact mem_insert.mpr (.inl a.symm)
    exact mem_insert_of_mem (mem_nbr.mpr ⟨u,a,mem_singleton.mpr v⟩)
  have r (x) (hx : x ∈ T) :
      (nbr (tint c) T {i} x).card ≤ ((nbr c S {i} x.1).card+1)*(k*m) := by
    apply le_trans _ (Nat.mul_le_mul_right _ (b _ (t.1 _ hx)))
    apply le_trans _ (fiber t (sel S fun z => c x.1 z = i))
    exact card_le_card fun _ hz => mem_sel.mpr ⟨(mem_nbr.mp hz).1,mem_sel.mpr
      ⟨t.1 _ (mem_nbr.mp hz).1,mem_singleton.mp (mem_nbr.mp hz).2.2⟩⟩
  rw [mass_rows]
  apply le_trans (sum_le_sum r)
  rw [← sum_mul]
  apply le_trans (Nat.mul_le_mul_right _ (outside_sum
    (g := fun x => (nbr c S {i} x).card+1) t.1 t.2))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mass_rows, mul_assoc,← sq]
  have j : mass c S {i}+S.card ≤ 3*d := by
    have bd := H.caps.sq.trans (bounds H R).2.2.1
    have u := H.caps.all i
    have v := H.cap
    omega
  exact (Nat.mul_le_mul j R.mult).trans (by linarith only [Nat.zero_le (d*d)])

lemma marked (i : C) : count T (fun r => mark c r = i) ≤ 2*d := by
  by_cases h : i ∈ B
  · apply le_trans _ ((H.caps.small i h).trans (Nat.mul_le_mul_left 2 (bounds H R).2.2.2))
    apply card_le_card
    intro r hr
    obtain ⟨u,l⟩ := mem_sel.mp hr
    obtain ⟨a,b,e,_⟩ := rec_mem R.sub u
    exact mem_pairs.mpr ⟨a,b,e,mem_singleton.mpr l⟩
  have e : sel T (fun r => mark c r = i) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨u,l⟩ := mem_sel.mp hr
    exact h (l ▸ (show mark c r ∈ B from (rec_mem R.sub u).2.2.2))
  simp [count,e]

lemma small_loss {x : V} (sx : x ∈ S) {f : V × V → V}
    (u : bounded S T f (k*m)) :
    count T (fun r => x = f r ∨ c x (f r) ∈ B) ≤ 2*d := by
  have l := (fiber u (nbr c S B x)).trans
    ((Nat.mul_le_mul_right _ (H.clip _ sx)).trans (show k*m*(k*m) ≤ d by rw [← sq]; exact R.mult))
  rw [two_mul]
  apply le_trans _ (Nat.add_le_add ((u.2 x).trans (bounds H R).2.1) l)
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro r hr
  obtain ⟨tr,h⟩ := mem_sel.mp hr
  by_cases e : x = f r
  · exact mem_union_left _ (mem_sel.mpr ⟨tr,e.symm⟩)
  exact mem_union_right _ (mem_sel.mpr ⟨tr,mem_nbr.mpr ⟨u.1 _ tr,e,h.resolve_left e⟩⟩)

lemma diag_loss (u : V) :
    count T (fun r => d < batch c Prod.fst T r.1 (c u r.2)) ≤ 2*d := by
  apply le_trans _ ((fee H).trans (Nat.mul_le_mul_left 2 (bounds H R).2.2.1))
  exact by_second R.sub (fun x y => d < batch c Prod.fst T x (c u y)) _
    (fun y _ => big_rows H (ends H R.sub).1 R.scale (c u y))

lemma two_projections (P : Finset V) :
    count T (fun r => r.1 ∈ P ∨ r.2 ∈ P) ≤ 2*P.card*d := by
  obtain ⟨u,v⟩ := ends H R.sub
  have hi := (bounds H R).2.1
  rw [two_mul,add_mul]
  apply le_trans _ (Nat.add_le_add ((fiber u P).trans (Nat.mul_le_mul_left _ hi))
    ((fiber v P).trans (Nat.mul_le_mul_left _ hi)))
  apply le_trans _ (card_union_le ..)
  exact card_le_card fun _ hr => mem_union.mpr ((mem_sel.mp hr).2.imp
    (fun a => mem_sel.mpr ⟨(mem_sel.mp hr).1,a⟩) (fun a => mem_sel.mpr ⟨(mem_sel.mp hr).1,a⟩))

end Rainbow.Routes.Port
