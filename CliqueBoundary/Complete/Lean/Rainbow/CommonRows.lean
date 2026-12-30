import Rainbow.NoStars
import Rainbow.Weighted
/-! High-degree mass in the original problem forces a shared column set.
Aside from the total on high rows there is no unproved input. -/
noncomputable section
open Finset
namespace Rainbow.Fans
open Routes Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {S W' T Y : Finset V} {B : Finset C}
    {r d A L h : ℕ} {v z : V}

omit [Fintype C] in
lemma many_agree (H : Caps c S B d A) (ys : Y ⊆ S) (ws : W' ⊆ nbr c S B z)
    (pos : 0 < W'.card) (close : ∀ y ∈ Y, 2 * count W' (mismatch c z y) ≤ W'.card) :
    Y.card ≤ 2*d := by
  let G (y j) := y ≠ j ∧ c y j = c z j
  have small (j) (hj : j ∈ W') : count Y (fun y => G y j) ≤ d := by
    obtain ⟨js,_,i⟩ := mem_nbr.mp (ws hj)
    apply le_trans _ (degree_bound H.sym js (H.small _ i))
    apply card_le_card
    intro y hy
    obtain ⟨u,a,b⟩ := mem_sel.mp hy
    exact mem_nbr.mpr ⟨ys u,a.symm,mem_singleton.mpr ((H.sym j y).trans b)⟩
  have row (y) (hy : y ∈ Y) : W'.card ≤ 2*count W' (G y) := by
    have t := split_count (U := W') (mismatch c z y) (G y) (fun j _ => by
      by_cases e : y = j
      · exact .inl (.inl e)
      by_cases k : c z j = c y j
      · exact .inr ⟨e,k.symm⟩
      exact .inl (.inr k))
    have g := close y hy
    omega
  have tot := below Y _ row
  rw [← mul_sum,swap_count Y W' G] at tot
  apply Nat.le_of_mul_le_mul_right _ pos
  linarith only [tot,times W' _ small]

lemma shrink {U : Finset V} {R : V → Prop} (ws : W' ⊆ U) :
    (W' \ sel W' R).card ≤ (U \ sel S R).card := by
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨ws a,fun h => b (mem_sel.mpr ⟨a,(mem_sel.mp h).2⟩)⟩

lemma common_rich (H : Caps c S B d A) (vs : v ∈ S)
    (ws : W' ⊆ nbr c S B z) (q : ℕ) :
    (W' \ sel W' (Rich c q v)).card ≤ count W' (mismatch c z v) + width q*d := by
  obtain ⟨O⟩ := off_rich c S q
  have few := or_self_iff.mp (alternative H O vs vs)
  apply le_trans _ (Nat.add_le_add_left few _)
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro j hj
  obtain ⟨a,b⟩ := mem_sdiff.mp hj
  by_cases t : mismatch c z v j
  · exact mem_union_left _ (mem_sel.mpr ⟨a,t⟩)
  obtain ⟨js,_,col⟩ := mem_nbr.mp (ws a)
  have e : c z j = c v j := by_contra fun l => t (.inr l)
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_nbr.mpr ⟨js,fun l => t (.inl l),e ▸ col⟩,
    fun l => b (mem_sel.mpr ⟨a,(mem_sel.mp l).2⟩)⟩)

set_option maxHeartbeats 1600000 in
theorem high_rows (H : Caps c S B d A) (cap : S.card ≤ A) (ts : T ⊆ S)
    (no : ¬Graph.Copy c univ (Target r)) (lp : 2 ≤ L)
    (large : ∀ u ∈ T, h + need r d + (r+1)*(width (quota r)*d) +
        2*L*(quota r+quota r*d+1) < (nbr c S B u).card)
    (D : ℕ) (total : 2*(D+A+quota r*A+4*L*quota r*A) <
      ∑ u ∈ T, (nbr c S B u).card) :
    ∃ v ∈ T, ∃ Y ⊆ T, let X := nbr c S B v
      h < X.card ∧ D < Y.card*X.card ∧ Y.card ≤ 2*d ∧
      (∀ y ∈ Y, L * count X (mismatch c v y) ≤ X.card) ∧
      ∀ y ∈ Y, (X \ sel X (Rich c (quota r) y)).card ≤
        X.card/L + width (quota r)*d := by
  let q := quota r
  let d' (v) := (nbr c S B v).card
  let view (s u) := (nbr c S B s \ sel S (Rich c q u)).card ≤ width q*d
  obtain ⟨O⟩ := off_rich c S q
  obtain ⟨s,st,rich⟩ : ∃ s ∈ T, D+A+q*A+4*L*q*A <
      ∑ u ∈ sel T (view s), d' u := by
    by_contra! fail
    exact not_le_of_gt total (weighted_tail H O T ts d' fail)
  let U := (sel T (view s)).erase s
  let Z := nbr c S B s
  have ut : U ⊆ T := fun _ a => (mem_sel.mp (mem_erase.mp a).2).1
  have see (u) (hu : u ∈ U) :
      (Z \ sel S (Rich c q u)).card ≤ width q*d := (mem_sel.mp (mem_erase.mp hu).2).2
  have bd (u) : d' u ≤ A := (card_filter_le ..).trans cap
  have sub : sel T (view s) ⊆ insert s U := by
    intro u hx
    by_cases e : u=s
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_erase.mpr ⟨e,hx⟩)
  have raw := sum_le_sum_of_subset (f := d') sub
  rw [sum_insert (show s ∉ U from not_mem_erase _ _)] at raw
  have plenty : D+q*A+4*L*q*A < ∑ u ∈ U, d' u := by have := bd s;omega
  have un : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty] at plenty;omega
    exact h
  obtain ⟨v,hv,max⟩ := exists_max_image U d' un
  let X := nbr c S B v
  have keep : D+q*A+4*L*q*A < U.card*X.card := plenty.trans_le (times U _ max)
  have zrich : need r d + r*(width q*d) ≤ count Z (Rich c q v) := by
    have big := large s st
    have loss : Z.card ≤ (Z \ sel Z (Rich c q v)).card + count Z (Rich c q v) :=
      card_le_card_sdiff_add_card
    have t := (shrink Subset.rfl).trans (see v hv)
    unfold Z q at *
    linarith only [t,big,loss,Nat.zero_le h,Nat.zero_le (2*L*(quota r+quota r*d+1))]
  have deny : ∀ P F I, ¬Arms c v s U X (fun _ _ => True) ∅ r P F I :=
    excludes_fixed H (ts st) Subset.rfl no (mem_erase.mp hv).1 zrich
      (fun y hy => (shrink Subset.rfl).trans (see y hy))
  have wide := large v (ut hv)
  have H' : Window c S B d A := ⟨H.sym,H.all,H.small⟩
  obtain ⟨Y,yu,close,loss⟩ := cluster_rows (L := L) (q := q) (r := r) (z := s) H' (ts (ut hv))
    (ut.trans ts) Subset.rfl (by unfold q;omega) (by unfold q quota;omega) deny
  have big : h < X.card := by unfold X;omega
  have gain : D < Y.card*X.card := by
    have top : X.card ≤ A := bd v
    linarith only [loss,keep,Nat.mul_le_mul_left q top]
  have ys := yu.trans (ut.trans ts)
  refine ⟨v,ut hv,Y,yu.trans ut,big,gain,many_agree H ys Subset.rfl
    (Nat.zero_lt_of_lt big) (fun y hy => (Nat.mul_le_mul_right _ lp).trans (close y hy)),close,?_⟩
  intro y hy
  apply (common_rich H (ys hy) Subset.rfl _).trans
  exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le (show 0 < L by omega)).mpr
    (by rw [mul_comm];exact close y hy)) _

end Rainbow.Fans
