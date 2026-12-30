import Rainbow.RecordCaps
/-! An ordinary choice of a middle vertex, followed by a choice
that also pays for a second, previously specified branch vertex. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes.Port
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {m A k d q h : ℕ}
    {T U : Finset (V × V)}

open Shielded
noncomputable def budget (h : ℕ) := 16*(10*h+6)+12
noncomputable def need (h : ℕ) := h*((10*h+6)*(h*budget h))+1
noncomputable def stage (c : V → V → C) (T : Finset (V × V)) (h d : ℕ) : ℕ → Finset (V × V) :=
  Nat.rec (motive := fun _ => Finset (V × V)) T
    (fun _ U => Shielded.flexible (tint c) (mark c) h (h*(budget h*d)) U)

lemma nested (c : V → V → C) (T : Finset (V × V)) (h d : ℕ) :
    Antitone (stage c T h d) :=
  antitone_nat_of_succ_le fun j => by
    rw [stage]
    exact fun _ e => (mem_sel.mp e).1

lemma back {j : ℕ} : stage c T h d j ⊆ T := by
  simpa only [stage] using nested c T h d (Nat.zero_le j)

variable {I : Finset V} {g : ℕ}
    (H : Field c S B m A k) (R : Pool c S B m k q g d T I)
variable [Fintype C]
include H R

lemma prune (hp : 1 ≤ h) (sub : U ⊆ T) :
    U.card ≤ (Shielded.flexible (tint c) (mark c) h (h*(budget h*d)) U).card +
      (10*h+6)*(h*(budget h*d)) := by
  have dp := (bounds H R).1
  have v : 2*d ≤ h*(budget h*d) := (Nat.mul_le_mul_right _ (show 2 ≤ budget h by
    unfold budget; omega)).trans (Nat.le_mul_of_pos_left _ hp)
  refine Shielded.spoke_peel (T := T) (fun r t => H.caps.sym _ _) (fun i =>
    (lifted H R i).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul v v)))
    (fun i => (marked H R i).trans v) ?_ le_rfl sub (by omega)
  intro r hr
  have sx := (rec_mem R.sub hr).1
  apply le_trans _ ((small_loss H R sx (ends H R.sub).1).trans v)
  apply card_le_card
  intro z hz
  obtain ⟨t,_,e⟩ := mem_nbr.mp hz
  refine mem_sel.mpr ⟨t,.inr ?_⟩
  have eq : c r.1 z.1 = c r.1 r.2 := mem_singleton.mp e
  rw [eq]
  exact (rec_mem R.sub hr).2.2.2

lemma dynamic (hp : 1 ≤ h) (sub : U ⊆ T) {r : V × V} (hr : r ∈ T) :
    let l := fun z : V × V => c r.1 z.2
    let A' := U \ sel T (fun z => d < batch c Prod.fst T z.1 (l z))
    U.card ≤ (Shielded.flexible (tint c) l h (h*(16*d)) A').card +
      ((10*h+6)*(h*(16*d))+2*d) := by
  intro l Y
  let Z := sel T fun z => d < batch c Prod.fst T z.1 (l z)
  have yt : Y ⊆ T := sdiff_subset.trans sub
  have dp := (bounds H R).1
  have v : 4*d ≤ h*(16*d) := (Nat.mul_le_mul_right _ (show 4 ≤ 16 by decide)).trans
    (Nat.le_mul_of_pos_left _ hp)
  have t : 2*d ≤ h*(16*d) := by omega
  have p : U.card ≤ Y.card + 2*d := card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left (diag_loss H R r.1) _)
  apply p.trans
  rw [← add_assoc]
  apply Nat.add_le_add_right
  refine Shielded.spoke_peel (T := Y) (fun s t => H.caps.sym _ _) (fun i =>
    ((mass_mono yt Subset.rfl).trans (lifted H R i)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul t t))) (fun i =>
      (csub yt (fun _ _ e => e)).trans ((R.light r hr i).trans v))
    ?_ le_rfl Subset.rfl (by omega)
  intro z hz
  have low : batch c Prod.fst T z.1 (l z) ≤ d := le_of_not_gt fun a =>
    (mem_sdiff.mp hz).2 (mem_sel.mpr ⟨yt hz,a⟩)
  apply le_trans _ (low.trans (by omega))
  exact card_le_card fun _ e => mem_sel.mpr ⟨yt (mem_nbr.mp e).1,mem_singleton.mp (mem_nbr.mp e).2.2⟩

lemma depth (hp : 1 ≤ h) (hg : need h ≤ g) : (stage c T h d h).Nonempty := by
  have est (j : ℕ) : T.card ≤ (stage c T h d j).card + j*((10*h+6)*(h*(budget h*d))) := by
    induction j with
    | zero => simp [stage]
    | succ j ih =>
      have r := prune H R hp (back (c := c) (T := T) (h := h) (d := d) (j := j))
      change (stage c T h d j).card ≤ (stage c T h d (j+1)).card +
        (10*h+6)*(h*(budget h*d)) at r
      rw [Nat.succ_mul]
      omega
  apply card_pos.mp
  have e := (Nat.mul_le_mul_right d hg).trans R.big
  unfold need at e
  linarith only [e,est h,(bounds H R).1]

lemma first (hp : 1 ≤ h) {r t : V × V} {j : ℕ}
    (hr : r ∈ stage c T h d (j+1)) (ht : t ∈ T)
    (P : Finset V) (F : Finset C) (pc : P.card ≤ h) (fc : F.card ≤ h) :
    ∃ w ∈ T, w.1 ∉ P ∧ c r.1 w.1 ∉ F ∧ c r.1 w.1 ∉ B ∧
      w ∈ Shielded.flexible (tint c) (fun z => c t.1 z.2) h (h*(16*d))
        (stage c T h d j \ sel T (fun z => d < batch c Prod.fst T z.1 (c t.1 z.2))) := by
  let U := stage c T h d j
  let W := Shielded.flexible (tint c) (fun z => c t.1 z.2) h (h*(16*d))
    (U \ sel T (fun z => d < batch c Prod.fst T z.1 (c t.1 z.2)))
  have ut : U ⊆ T := back
  have wu : W ⊆ U := fun _ z => (mem_sdiff.mp (mem_sel.mp z).1).1
  have gone : (U \ W).card ≤ (10*h+6)*(h*(16*d))+2*d := by
    have a : U.card ≤ W.card + _ := dynamic H R hp ut ht
    have b := card_sdiff_add_card_eq_card wu
    omega
  let Z := (U \ W) ∪ (sel T (fun z => z.1 ∈ P ∨ z.2 ∈ P) ∪
    sel T (fun z => r.1 = z.1 ∨ c r.1 z.1 ∈ B))
  have endr := (rec_mem R.sub (back hr)).1
  have bound : Z.card ≤ h*(budget h*d) := by
    apply le_trans (card_union_le ..)
    apply le_trans (Nat.add_le_add gone ((card_union_le ..).trans
      (Nat.add_le_add (two_projections H R P) (small_loss H R endr (ends H R.sub).1))))
    unfold budget
    linarith only [Nat.mul_le_mul_right d pc,Nat.mul_le_mul_right d hp,Nat.zero_le d]
  rw [stage] at hr
  obtain ⟨w,hw,out,_,free,_⟩ := (mem_sel.mp hr).2 F (by omega) Z bound
  have tw := ut hw
  have ok : w ∈ W := by_contra fun n => out (mem_union_left _ (mem_sdiff.mpr ⟨hw,n⟩))
  exact ⟨w,tw,fun a => out (mem_union_right _ (mem_union_left _
    (mem_sel.mpr ⟨tw,.inl a⟩))),free,fun a => out (mem_union_right _ (mem_union_right _
    (mem_sel.mpr ⟨tw,.inr a⟩))),ok⟩

end Rainbow.Routes.Port
