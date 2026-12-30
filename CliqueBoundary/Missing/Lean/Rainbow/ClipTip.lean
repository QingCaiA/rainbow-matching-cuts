import Rainbow.FarRows
import Rainbow.SumBands
/-! A subdivision of K₆ minus one edge. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {T U : Finset (V × V)} {z : V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}

variable {x y w s v : V} {J : Finset C} {b : ℕ}


noncomputable def goodN (c : V → V → C) (S : Finset V) (J : Finset C) (z x : V) :=
  sel (nbr c S J x) (Rich c 50 z)

noncomputable def thick (c : V → V → C) (S : Finset V) (J : Finset C) (z : V) (d : ℕ) :=
  sel S fun x => 10^7*d < (goodN c S J z x).card

noncomputable def rad (A : ℕ) := Nat.sqrt A+1
noncomputable def cutoff (A : ℕ) := 10^15*rad A

lemma capacity (A : ℕ) : A ≤ (rad A)^2 := by rw [sq]; exact (Nat.lt_succ_sqrt A).le
lemma ceiling {A : ℕ} (ap : 1 ≤ A) : (rad A)^2 ≤ 4*A := by
  have x : 1 ≤ Nat.sqrt A := Nat.le_sqrt.mpr (by simpa)
  unfold rad
  have u := Nat.pow_le_pow_left (show A.sqrt+1 ≤ 2*A.sqrt by omega) 2
  linarith only [u,Nat.sqrt_le' A]

namespace HubData
variable (H : HubData c S B b A z X)
include H

lemma no_entry (sm : ∀ i ∈ J, mass c S {i} ≤ 2*m) (lt : m+1 < (clan c S z).card)
    (hy : y ∈ S) (ne : x ≠ y) (e : c x y ∈ J) : x ∉ clan c S z := by
  intro h
  exact not_le_of_gt lt ((class_degree H.caps.sym h hy ne).trans
    (Nat.add_le_add_right (degree_bound H.caps.sym hy (sm _ e)) _))

lemma little (sm : ∀ i ∈ J, mass c S {i} ≤ 2*m) (ld : m ≤ rad A) :
    Caps c S J (rad A) A :=
  ⟨H.caps.sym,Nat.succ_pos _,capacity _,H.caps.all,
    fun _ hi => (sm _ hi).trans (Nat.mul_le_mul_left _ ld)⟩

lemma top_mass (sm : ∀ i ∈ J, mass c S {i} ≤ 2*m)
    (lt : m+1 < (clan c S z).card) (ld : m ≤ rad A) :
    (∑ x ∈ thick c S J z (rad A), (nbr c S J x).card) ≤ 100000*(rad A)^2 := by
  let L := thick c S J z (rad A)
  have sub : L ⊆ S := fun _ h => (mem_sel.mp h).1
  have many (s) (hs : s ∈ L) : 10^7*rad A < (goodN c S J z s).card :=
    (mem_sel.mp hs).2
  have ext (s) (hs : s ∈ L) : s ∉ clan c S z := by
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (many s hs))
    obtain ⟨v,n,l⟩ := mem_nbr.mp (mem_sel.mp hy).1
    exact H.no_entry sm lt v n l
  have K := H.little sm ld
  have incl (s) : goodN c S J z s ⊆ nbr c S J s := fun _ h => (mem_sel.mp h).1
  by_contra! excess
  have large (s) (hs : s ∈ L) : 10^6*rad A < (nbr c S J s).card :=
    lt_of_lt_of_le (by have := many s hs;omega : 10^6*rad A < (goodN c S J z s).card)
      (card_le_card (incl s))
  obtain ⟨s,hs,g⟩ := high_clan K H.no H.short sub large excess
  have num : 4 < (clan c S s).card := by
    by_contra! l
    have a : (nbr c S J s).card ≤ (rad A)^2 := (card_filter_le ..).trans
      (H.short.trans K.sq)
    exact not_le_of_gt g (Nat.mul_le_mul (by omega) a)
  have bad := opposite K H.no (sub hs) num
    (show ¬Same c s z from fun h => ext s hs (mem_sel.mpr ⟨sub hs,h.rev⟩))
    (incl s) (fun _ h => (mem_sel.mp h).2)
  have := many s hs
  omega

lemma truncate (sm : ∀ i ∈ J, mass c S {i} ≤ 2*m)
    (lt : m+1 < (clan c S z).card) (ld : m ≤ rad A) :
    ∃ Y ⊆ S, Rows c Y J m A (cutoff A) ∧ mass c S J ≤ mass c Y J + 800000*A := by
  let L := thick c S J z (rad A)
  let Y := S \ L
  have sub : Y ⊆ S := sdiff_subset
  have sz : S \ Y ⊆ L := fun _ h => by
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    exact by_contra fun g => b (mem_sdiff.mpr ⟨a,g⟩)
  have d := mass_drop H.caps.sym J sub
  have cost := (sum_le_sum_of_subset (f := fun x => (nbr c S J x).card) sz).trans
    (H.top_mass sm lt ld)
  have Ap : 1 ≤ A := (card_pos.mpr ⟨z,H.root⟩).trans_le H.short
  have K := (H.little sm ld).sub sub Subset.rfl
  refine ⟨Y,sub,⟨K.sym,(card_le_card sub).trans H.short,K.all,
    fun i hi => (mass_mono sub Subset.rfl).trans (sm _ hi),?_⟩,?_⟩
  · intro x hx
    apply le_trans (card_le_card (filter_subset_filter _ sub))
    let W := nbr c S J x
    rcases W.eq_empty_or_nonempty with nil|⟨v,hv⟩
    · change W.card ≤ _;rw [nil];simp
    have s := sub hx
    have t := mem_nbr.mp hv
    have out := H.no_entry sm lt t.1 t.2.1 t.2.2
    have low : count W (Rich c 50 z) ≤ 10^7*rad A :=
      le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_sel.mpr ⟨s,h⟩)
    let R := sel W fun y => ¬ Rich c 50 z y
    have r (y) (hy : y ∈ R) := mem_nbr.mp (mem_sel.mp hy).1
    have ys : R ⊆ S := fun _ h => (r _ h).1
    have mb : m ≤ b := by have := H.widthZ;omega
    have bound : R.card ≤ labelCost*m+levy A X.card := by
      apply H.dark_charge s out ys mb sm
      · intro y hy
        have e := r y hy
        have free := H.no_entry sm lt s e.2.1.symm ((H.caps.sym x y) ▸ e.2.2)
        exact ⟨e.2.1,e.2.2,H.is_dark e.1 free (mem_sel.mp hy).2⟩
      intro i hi
      apply le_trans _ (degree_bound H.caps.sym s (sm i hi))
      exact card_le_card fun _ h => mem_nbr.mpr
        ⟨ys (mem_sel.mp h).1,(r _ (mem_sel.mp h).1).2.1,mem_singleton.mpr (mem_sel.mp h).2⟩
    have split : W.card ≤ 10^7*rad A+(labelCost*m+levy A X.card) :=
      (split_count _ _ (fun _ _ => em _)).trans (Nat.add_le_add low bound)
    have fee := H.levy_le
    change W.card ≤ _
    unfold labelCost at split
    unfold cutoff
    unfold rad at *
    omega
  linarith only [cost,d,ceiling Ap]

end HubData
end Rainbow.Diamond
