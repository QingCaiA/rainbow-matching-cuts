import Rainbow.Internal
import Rainbow.DegreeBands
/-! Two reserved vertices on one four-pole core. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {θ : C} {T U : Finset (V × V)} {z : Bool → V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}


variable (H : Rows c S B m A D)
include H
lemma clips (st : T ⊆ oriented c S B m) :
    bounded S T Prod.fst (D) ∧ bounded S T Prod.snd (D) := by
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
    exact mem_nbr.mpr ⟨a,b.symm,(H.sym _ _) ▸ h⟩
  have miss : sel T (fun r => r.2 = v) = ∅ := eq_empty_iff_forall_not_mem.mpr
    (fun r hr => s ((mem_sel.mp hr).2 ▸ (g _ (mem_sel.mp hr).1).2.1))
  simp [count,miss]



lemma all_bands (liveB : θ ∉ B) (st : T ⊆ oriented c S B m)
    (zi : Function.Injective z) (ends' : ∀ r ∈ T, Ready c z r.1 ∧ Ready c z r.2)
    (no : ¬ Safe c θ) :
    T.card ≤ blockCost*((Nat.log 2 S.card+1)*basis m A D + 10000*S.card*tip m) := by
  let h (y : V) := count T (fun r => r.2 = y)
  obtain ⟨dx,dy⟩ := clips H st
  have limit (v) (_ : v ∈ S) : h v ≤ S.card :=
    card_le_card_of_injOn Prod.fst (fun _ hr => dx.1 _ (mem_sel.mp hr).1)
      (fun _ hr _ ht e => Prod.ext e ((mem_sel.mp hr).2.trans (mem_sel.mp ht).2.symm))
  obtain ⟨J,Y,len,part,total,disj⟩ := Layer.crown_bands S h 1 le_rfl limit
  let L (p : ℕ) := sel T fun r => r.2 ∈ Y p
  have nn (p) (hp : p ∈ J) : (L p).card = ∑ y ∈ Y p, h y := by
    unfold h
    rw [swap_count (Y p) T (fun y r => r.2 = y)]
    have v (r : V × V) : count (Y p) (fun y => r.2 = y) = if r.2 ∈ Y p then 1 else 0 := by
      have h : sel (Y p) (fun y => r.2 = y) = if r.2 ∈ Y p then {r.2} else ∅ := by
        ext y
        split_ifs with ok
        · simp only [mem_sel,mem_singleton]
          exact ⟨fun t => t.2.symm,fun t => ⟨t.symm ▸ ok,t.symm⟩⟩
        exact ⟨fun u => (ok ((mem_sel.mp u).2.symm ▸ (mem_sel.mp u).1)).elim,
          fun u => (not_mem_empty _ u).elim⟩
      rw [count,h]
      split <;> simp
    rw [sum_congr (s₁ := T) (s₂ := T) rfl (fun r _ => v r)]
    unfold L sel
    rw [card_eq_sum_ones,sum_filter]
    apply sum_congr rfl
    intro r _
    by_cases h : r.2 ∈ Y p
    · rw [if_pos h,if_pos h]
    rw [if_neg h,if_neg h]
  have each (p) (hp : p ∈ J) :
      (∑ y ∈ Y p, h y) ≤ blockCost*(basis m A D+10000*(Y p).card*tip m) := by
    obtain ⟨l,s,t⟩ := part p hp
    have sub : L p ⊆ T := fun _ u => (mem_sel.mp u).1
    have bound : bounded S (L p) Prod.snd (2*p) := by
      refine ⟨(dy.sub sub).1,?_⟩
      intro v
      rcases (sel (L p) fun r => r.2 = v).eq_empty_or_nonempty with nil|⟨r,hr⟩
      · simp [count,nil]
      obtain ⟨u,rfl⟩ := mem_sel.mp hr
      exact (csub sub (fun _ _ a => a)).trans (t _ (mem_sel.mp u).2).2.le
    have b : Band c S B m D (L p) (Y p) p (L p).card :=
      ⟨sub.trans st,dx.sub sub,dy.sub sub,bound,fun _ h => (mem_sel.mp h).2,
        (below _ _ (f := h) (fun _ h => (t _ h).1)).trans (nn _ hp).ge⟩
    rw [← nn p hp]
    exact (band_bound H b liveB zi (fun r hr => ends' r (sub hr)) no rfl).le
  have sum : (∑ y ∈ S, h y) = T.card := by
    unfold h
    rw [swap_count S T (fun y r => r.2 = y)]
    have one (r : V × V) (hr : r ∈ T) : count S (fun y => r.2 = y) = 1 := by
      have eq : sel S (fun y => r.2 = y) = {r.2} := by
        ext y
        simp only [mem_sel,mem_singleton]
        exact ⟨fun h => h.2.symm,fun h => ⟨h.symm ▸ dy.1 _ hr,h.symm⟩⟩
      rw [count,eq,card_singleton]
    simpa using sum_congr (s₁ := T) (s₂ := T) rfl one
  have r := sum_le_sum each
  rw [total h (fun _ _ z => by omega),sum,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,
    ← sum_mul,← mul_sum] at r
  have g : (∑ j ∈ J, (Y j).card) ≤ S.card := by simpa using disj (fun _ => 1)
  exact r.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ len)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g))))

end Rainbow.Diamond
