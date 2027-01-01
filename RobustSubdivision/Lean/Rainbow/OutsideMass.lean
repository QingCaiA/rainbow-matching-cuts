import Rainbow.ThreeSpokes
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

namespace HubData
variable (H : HubData c θ S B b A z X)
include H


lemma support_limit {i : C} (_ys : Y ⊆ S)
    (big : ∀ y ∈ Y, X.card ≤ 100*count X (fun t => c y t = i)) :
    Y.card ≤ 400*(A/X.card+1) := by
  have total := sum_le_sum big
  rw [sum_const,smul_eq_mul,← mul_sum] at total
  have bound := sum_le_sum (s := Y) (fun v _ => line_size c X v i)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at bound
  have cost := (total_rows H.sub _ys _).trans (H.caps.all i)
  have h := H.huge
  have bp := H.caps.pos
  have xp : 0 < X.card := by omega
  have l : A < A/X.card*X.card+X.card := Nat.lt_div_mul_add xp
  apply Nat.le_of_mul_le_mul_right _ xp
  linarith only [cost,total,bound,l,Nat.mul_le_mul_left Y.card (show 200 ≤ X.card by omega)]

set_option maxHeartbeats 1200000 in
lemma outside_mass (live : θ ∉ J) (K : Rows c Y J m A D) (_ys : Y ⊆ S) (mb : m ≤ b) (base : ∀ i ∈ J, mass c S {i} ≤ 2*m)
    (st : T ⊆ oriented c Y J m)
    (rec : ∀ r ∈ T, CrossingRecord c θ S X J z r) :
    T.card ≤ 10^12*(basis m A D+S.card*(A/X.card+1)) := by
  let P (v : V) := v ∈ S ∧ v ∉ clan c θ S z ∧ ¬ Served c θ S X z v
  have pick (v) : ∃ i, P v → X.card ≤ 100*count X (fun t => c v t = i) := by
    by_cases h : P v
    · obtain ⟨i,g⟩ := H.dominant h.1 h.2.1 h.2.2
      exact ⟨i,fun _ => g⟩
    exact ⟨c z z,fun u => (h u).elim⟩
  choose g big using pick
  have active (r) (hr : r ∈ T) : P r.2 :=
    ⟨(rec r hr).2.1,(rec r hr).2.2.2.2.2.1,(rec r hr).2.2.2.2.2.2.2⟩
  have high (r) (hr : r ∈ T) := big r.2 (active r hr)
  have no (r) (hr : r ∈ T) : g r.2 ∉ J := by
    intro a
    have v := high r hr
    have t := H.huge
    have l : count X (fun w => c r.2 w = g r.2) ≤ m+1 := by
      have cap : mass c S {g r.2} ≤ 2*m := base _ a
      apply le_trans (line_size ..)
      exact Nat.add_le_add_right ((card_le_card (filter_subset_filter _ H.sub)).trans
        (degree_bound H.caps.sym (active r hr).1 cap)) 1
    have := H.caps.pos
    omega
  let h := 400*(A/X.card+1)
  have fibers (i) : count S (fun v => P v ∧ g v = i) ≤ h := by
    apply H.support_limit (i := i) (show sel S (fun v => P v ∧ g v = i) ⊆ S from
      fun _ u => (mem_sel.mp u).1)
    intro v hv
    obtain ⟨_,u,rfl⟩ := mem_sel.mp hv
    exact big _ u
  apply le_of_not_gt
  intro large
  let d := T.card/10000
  have dp : 1 ≤ d := by unfold basis at large;unfold d;omega
  let Bad (r : V × V) := d < batch c Prod.fst T r.1 (g r.2)
  let Z := sel T Bad
  have inside (r) (hr : r ∈ T) := (rec r hr).1
  have lim (x) (_ : x ∈ S) :
      count T (fun r => Bad r ∧ r.1 = x)*1 ≤ 10000*h := by
    let F := popular T (fun r => {c x r.1}) d
    have size : F.card ≤ 10000 := by
      have a : F.card*(d+1) ≤ T.card*1 := pop_bound _ _ _ (by simp)
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
      have q : T.card < 10000*(d+1) := by unfold d;omega
      linarith only [q,a]
    apply le_trans _ (Nat.mul_le_mul_right h size)
    apply tagged (e := Prod.snd) (G := fun v i => P v ∧ g v = i) S
      (fun _ h => (active _ h).1) _ _ (fun i _ => (Nat.mul_one _).le.trans (fibers i))
    · intro r hr u
      refine ⟨g r.2,mem_pop.mpr ?_,active _ hr,rfl⟩
      rw [← u.2]
      exact lt_of_lt_of_le u.1 (smaller fun _ _ a => mem_singleton.mpr a.symm)
    exact fun _ h _ k e => Prod.ext ((mem_sel.mp h).2.2.trans (mem_sel.mp k).2.2.symm) e
  have few : Z.card ≤ S.card*(10000*h) := (Nat.mul_one Z.card).ge.trans
    (via Prod.fst Bad S inside lim)
  let U := T \ Z
  have ut : U ⊆ T := sdiff_subset
  have pay : T.card ≤ U.card+Z.card := card_le_card_sdiff_add_card
  have charge : 10^7*(basis m A D+S.card*h) ≤ T.card := by
    unfold h
    linarith only [large,Nat.zero_le (basis m A D),Nat.zero_le (S.card*(A/X.card+1))]
  have fee : 10*(4*D+2*m+(D+D^2)) ≤ d := by unfold basis at charge;unfold d;omega
  have fit : Shielded.cost 10*d ≤ U.card := by
    unfold Shielded.cost d
    linarith only [charge,few,pay,Nat.mul_div_le T.card 10000,Nat.zero_le (basis m A D)]
  obtain ⟨dx,dy⟩ := clips K (ut.trans st)
  have marks (i) (hi : i ∈ J) : count U (fun t => c t.1 t.2 = i) ≤ 2*m := by
    apply le_trans _ (K.small i hi)
    apply card_le_card
    intro t ht
    obtain ⟨r,a⟩ := mem_sel.mp ht
    have l := rec_mem st (ut r)
    exact mem_pairs.mpr ⟨l.1,l.2.1,l.2.2.1,mem_singleton.mpr a⟩
  have bound (r) (hr : r ∈ U) : count U (Conflict c J r) ≤ 4*D+2*m+(D+D^2) := by
    have l := rec_mem st (ut hr)
    exact (unions (dx.2 _) (unions (dx.2 _) (unions (dy.2 _) (unions (dy.2 _)
      (unions (marks _ l.2.2.2) (small_row K dx l.1)))))).trans (by omega)
  have de : basis m A D ≤ d := by unfold d;omega
  unfold basis at de
  apply H.three_spokes live g (fun _ u => rec _ (ut u)) (fun _ u => high _ (ut u))
    (fun _ u => no _ (ut u)) fit dp bound fee (weigh K dx (by omega) (by omega))
  · intro i
    have first (v) (_hv : v ∈ S) :
        count U (fun r => g r.2 = i ∧ r.1 = v)*1 ≤ h := by
      rw [mul_one]
      apply le_trans _ (fibers i)
      apply card_le_card_of_injOn Prod.snd
      · intro r hr
        obtain ⟨a,b,_⟩ := mem_sel.mp hr
        exact mem_sel.mpr ⟨(active _ (ut a)).1,active _ (ut a),b⟩
      exact fun _ h _ k e => Prod.ext ((mem_sel.mp h).2.2.trans (mem_sel.mp k).2.2.symm) e
    have a := via Prod.fst _ S (fun r u => inside r (ut u)) first
    rw [mul_one] at a
    unfold d
    omega
  intro r hr
  have q : batch c Prod.fst T r.1 (g r.2) ≤ d :=
    le_of_not_gt fun e => (mem_sdiff.mp hr).2 (mem_sel.mpr ⟨ut hr,e⟩)
  exact (card_le_card fun _ h => mem_sel.mpr
    ⟨ut (mem_nbr.mp h).1,mem_singleton.mp (mem_nbr.mp h).2.2⟩).trans q

end HubData
end Rainbow.Diamond
