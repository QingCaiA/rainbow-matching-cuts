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
    {c : V → V → C} {θ : C} {T U : Finset (V × V)} {z : V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}

variable {x y w s v : V} {J : Finset C} {b : ℕ}


noncomputable def rad (A : ℕ) := Nat.sqrt A+1
noncomputable def cutoff (A : ℕ) := 10^15*rad A

lemma capacity (A : ℕ) : A ≤ (rad A)^2 := by rw [sq]; exact (Nat.lt_succ_sqrt A).le
lemma ceiling {A : ℕ} (ap : 1 ≤ A) : (rad A)^2 ≤ 4*A := by
  have x : 1 ≤ Nat.sqrt A := Nat.le_sqrt.mpr (by simpa)
  unfold rad
  have u := Nat.pow_le_pow_left (show A.sqrt+1 ≤ 2*A.sqrt by omega) 2
  linarith only [u,Nat.sqrt_le' A]

namespace HubData
variable (H : HubData c θ S B b A z X)
include H

lemma little (sm : ∀ i ∈ J, mass c S {i} ≤ 2*m) (ld : m ≤ rad A) :
    Caps c S J (rad A) A :=
  ⟨H.caps.sym,Nat.succ_pos _,capacity _,H.caps.all,
    fun _ hi => (sm _ hi).trans (Nat.mul_le_mul_left _ ld)⟩

/-- Charge each column only to erased entries in that same column. -/
lemma column (live : θ ∉ J) (sm : ∀ i ∈ J, mass c S {i} ≤ 2*m)
    (lt : m+1 < (group c θ S X z).card/8) (hy : y ∈ S) :
    (nbr c (group c θ S X z) J y).card ≤ (nbr c S {θ} y).card := by
  let Z := group c θ S X z
  let D := nbr c Z J y
  rcases D.eq_empty_or_nonempty with nil|⟨u,hu⟩
  · change D.card ≤ _
    rw [nil]; simp
  obtain ⟨uz,n,j⟩ := mem_nbr.mp hu
  have q : c u y ≠ θ := fun e => live (((H.caps.sym y u).trans e) ▸ j)
  have sub : Z ⊆ S := fun _ h => (mem_sel.mp (mem_sel.mp h).1).1
  have eq (v) (hv : v ∈ Z) (ne : y ≠ v) (g : c y v ≠ θ) : c y v = c y u :=
    (H.caps.sym _ _).trans ((H.silent hv uz y ne.symm n.symm
      (by rwa [H.caps.sym]) q).trans (H.caps.sym _ _))
  have bd := degree_bound H.caps.sym hy (sm _ j)
  have small : D.card ≤ m := by
    apply le_trans _ bd
    apply card_le_card
    intro v hv
    obtain ⟨vz,ne,f⟩ := mem_nbr.mp hv
    exact mem_nbr.mpr ⟨sub vz,ne,mem_singleton.mpr (eq v vz ne fun e => live (e ▸ f))⟩
  have size : Z.card ≤ (m+(nbr c S {θ} y).card)+1 := by
    apply le_trans _ (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right bd _)) 1)
    apply le_trans _ (card_insert_le y _)
    apply card_le_card
    intro v hv
    by_cases l : y = v
    · exact mem_insert.mpr (.inl l.symm)
    apply mem_insert_of_mem
    by_cases g : c y v = θ
    · exact mem_union_right _ (mem_nbr.mpr ⟨sub hv,l,mem_singleton.mpr g⟩)
    exact mem_union_left _ (mem_nbr.mpr ⟨sub hv,l,mem_singleton.mpr (eq v hv l g)⟩)
  change m+1 < Z.card/8 at lt
  change D.card ≤ _
  omega

lemma mute_mass (live : θ ∉ J) (sm : ∀ i ∈ J, mass c S {i} ≤ 2*m)
    (lt : m+1 < (group c θ S X z).card/8) :
    (∑ x ∈ clan c θ S z, (nbr c S J x).card) ≤ 2*A + 32*S.card*(A/X.card+1) := by
  let Z := group c θ S X z
  let D := clan c θ S z \ Z
  have zs : Z ⊆ clan c θ S z := fun _ h => (mem_sel.mp h).1
  have main : (∑ x ∈ Z, (nbr c S J x).card) ≤ 2*A := by
    have sw := swap_count Z S (fun x y => x ≠ y ∧ c x y ∈ J)
    have flip (y : V) : count Z (fun x => x ≠ y ∧ c x y ∈ J) ≤ (nbr c Z J y).card := by
      apply card_le_card
      intro v hv
      obtain ⟨a,n,g⟩ := mem_sel.mp hv
      exact mem_nbr.mpr ⟨a,n.symm,(H.caps.sym v y) ▸ g⟩
    have p := (sum_le_sum (s := S) (fun y h => (flip y).trans (H.column live sm lt h))).trans
      ((total_rows Subset.rfl Subset.rfl _).trans (H.caps.all θ))
    rw [← sw] at p
    exact (sum_le_sum (s := Z) (fun v _ => show (nbr c S J v).card ≤
      count S (fun y => v ≠ y ∧ c v y ∈ J) from card_le_card fun _ h =>
        mem_sel.mpr (mem_nbr.mp h))).trans p
  have xs : D ⊆ S := fun _ h => (mem_sel.mp (mem_sdiff.mp h).1).1
  have each (v) (h : v ∈ D) : X.card ≤ 16*(nbr c S {θ} v).card := by
    obtain ⟨u,g⟩ := mem_sdiff.mp h
    have a : ¬Near c X z v := fun e => g (mem_sel.mpr ⟨u,e⟩)
    have t := omit_cost H.caps H.mask H.live (mem_sel.mp u).2
    have i := H.huge
    have j := H.caps.pos
    unfold Near at a
    omega
  have loss := below D _ each
  rw [← mul_sum] at loss
  have price := (total_rows Subset.rfl xs _).trans (H.caps.all θ)
  have dp : 0 < X.card := lt_of_le_of_lt (Nat.zero_le _) H.huge
  have lim : D.card ≤ 32*(A/X.card+1) := by
    apply Nat.le_of_mul_le_mul_right _ dp
    have e : A < A/X.card*X.card+X.card := Nat.lt_div_mul_add dp
    linarith only [price,loss,e]
  have cap := times D S.card (fun v _ => show (nbr c S J v).card ≤ S.card from card_filter_le ..)
  rw [← sum_sdiff zs]
  unfold D Z at *
  linarith only [main,cap,Nat.mul_le_mul_right S.card lim]

lemma trim (live : θ ∉ J) (sm : ∀ i ∈ J, mass c S {i} ≤ 2*m)
    (lt : m+1 < (group c θ S X z).card/8) (ld : m ≤ rad A) :
    ∃ Y ⊆ S, (∀ y ∈ Y, y ∉ clan c θ S z) ∧ Rows c Y J m A (cutoff A) ∧
      mass c S J ≤ mass c Y J + 900000*A + 64*S.card*(A/X.card+1) := by
  let P := S \ clan c θ S z
  let Y := sel P fun v => (nbr c P J v).card ≤ cutoff A
  let L := P \ Y
  have ps : P ⊆ S := sdiff_subset
  have out (v) (hv : v ∈ P) := (mem_sdiff.mp hv).2
  have sub : Y ⊆ P := fun _ h => (mem_sel.mp h).1
  have ys := sub.trans ps
  have ls : L ⊆ P := sdiff_subset
  have K := (H.little sm ld).sub ps Subset.rfl
  have wide (v) (hv : v ∈ L) : cutoff A < (nbr c P J v).card :=
    lt_of_not_ge fun e => (mem_sdiff.mp hv).2 (mem_sel.mpr ⟨ls hv,e⟩)
  have cost : (∑ x ∈ L, (nbr c P J x).card) ≤ 100000*(rad A)^2 := by
    by_contra! excess
    obtain ⟨x,hx,U,us,_,many,near⟩ := focus K live H.no ((card_le_card ps).trans H.short)
      (R := nbr c P J) (fun _ => Subset.rfl) ls
      (fun v h => by have r := wide v h;unfold cutoff at r;omega) excess
    have mx := wide x hx
    unfold cutoff at mx
    obtain ⟨w,p,f,g⟩ := speak (show ¬Mute c θ x z from fun h =>
      out x (ls hx) (mem_sel.mpr ⟨ps (ls hx),h.rev⟩))
    apply H.no
    refine near_join K (ls hx) Subset.rfl (by omega) p f g ?_ (us.trans ls) many near
    let W := nbr c P J x
    let R := sel W fun y => ¬Rich c 50 z y
    have r (y) (hy : y ∈ R) := mem_nbr.mp (mem_sel.mp hy).1
    have rs : R ⊆ S := fun _ h => ps (r _ h).1
    have mb : m ≤ b := by have := H.enough;omega
    have bound : R.card ≤ labelCost*m+levy A X.card := by
      apply H.dark_charge (ps (ls hx)) (out x (ls hx)) rs mb sm
      · intro y hy
        have e := r y hy
        exact ⟨e.2.1,e.2.2,H.is_dark (ps e.1) (out _ e.1)
          (fun u => (mem_sel.mp hy).2 (u _ H.bz))⟩
      intro i hi
      apply le_trans _ (degree_bound H.caps.sym (ps (ls hx)) (sm i hi))
      exact card_le_card fun _ h => mem_nbr.mpr
        ⟨rs (mem_sel.mp h).1,(r _ (mem_sel.mp h).1).2.1,mem_singleton.mpr (mem_sel.mp h).2⟩
    have fee := H.levy_le
    change 4*R.card ≤ _
    unfold labelCost at bound
    unfold rad at *
    omega
  have ap : 1 ≤ A := (card_pos.mpr ⟨z,H.root⟩).trans_le H.short
  refine ⟨Y,ys,fun v h => out v (sub h),⟨K.sym,(card_le_card ys).trans H.short,
    (K.sub sub Subset.rfl).all,fun i hi => (mass_mono ys Subset.rfl).trans (sm _ hi),
    fun _ h => (card_le_card (filter_subset_filter _ sub)).trans (mem_sel.mp h).2⟩,?_⟩
  have sz : S \ P ⊆ clan c θ S z := fun _ h => by_contra fun g =>
    (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,g⟩)
  have d := (sum_le_sum_of_subset (f := fun x => (nbr c S J x).card) sz).trans
    (H.mute_mass live sm lt)
  unfold L at cost
  linarith only [cost,d,mass_drop H.caps.sym J ps,mass_drop H.caps.sym J sub,ceiling ap,
    Nat.zero_le A]

end HubData
end Rainbow.Diamond
