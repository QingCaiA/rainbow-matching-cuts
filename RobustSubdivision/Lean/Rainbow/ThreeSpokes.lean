import Rainbow.Attach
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


def Conflict (c : V → V → C) (J : Finset C) (r t : V × V) : Prop :=
  t.1 = r.1 ∨ t.1 = r.2 ∨ t.2 = r.1 ∨ t.2 = r.2 ∨
    c t.1 t.2 = c r.1 r.2 ∨ c r.1 t.1 ∈ J

lemma separated_sym (sym : ∀ x y, c x y = c y x) (r t : V × V)
    (h : Conflict c J r t) : Conflict c J t r := by
  unfold Conflict at *
  rw [sym t.1 r.1]
  rcases h with h|h|h|h|h|h
  · exact .inl h.symm
  · exact .inr (.inr (.inl h.symm))
  · exact .inr (.inl h.symm)
  · exact .inr (.inr (.inr (.inl h.symm)))
  · exact .inr (.inr (.inr (.inr (.inl h.symm))))
  exact .inr (.inr (.inr (.inr (.inr h))))

def CrossingRecord (c : V → V → C) (θ : C) (S X : Finset V) (J : Finset C) (z : V) (r : V × V) :=
  r.1 ∈ S ∧ r.2 ∈ S ∧ r.1 ≠ r.2 ∧ c r.1 r.2 ∈ J ∧
  r.1 ∉ clan c θ S z ∧ r.2 ∉ clan c θ S z ∧ Calm c X r.1 ∧ ¬Served c θ S X z r.2

namespace HubData
variable (H : HubData c θ S B b A z X)
include H

set_option maxHeartbeats 1600000 in
lemma three_spokes (live : θ ∉ J) (g : V → C) (good : ∀ r ∈ T, CrossingRecord c θ S X J z r)
    (large : ∀ r ∈ T, X.card ≤ 100*count X (fun t => c r.2 t = g r.2))
    (free : ∀ r ∈ T, g r.2 ∉ J)
    (fit : Shielded.cost 10*d ≤ T.card) (dp : 1 ≤ d)
    (bound : ∀ r ∈ T, count T (Conflict c J r) ≤ u) (paid : 10*u ≤ d)
    (cap : ∀ i, mass (Port.tint c) T {i} ≤ 2*(d*d))
    (fib : ∀ i, count T (fun r => g r.2 = i) ≤ d)
    (diag : ∀ r ∈ T, (nbr (Port.tint c) T {g r.2} r).card ≤ d) : False := by
  obtain ⟨f,loc,_,label,apart,clean,fresh,skip,uniq⟩ := Shielded.labelled_forest (X := Fin 3)
    (F := {θ}) (l := fun r : V × V => g r.2) (c := Port.tint c) along_sym along_no along_thin
    (separated_sym H.caps.sym) bound (fun x y => H.caps.sym x.1 y.1)
    cap fib diag paid (by simp) fit dp
  obtain ⟨s,hs,ne,_⟩ := H.spare z
  have facts (i) := good (f i) (loc i)
  have away (i) : (f i).1 ≠ s ∧ (f i).1 ≠ z ∧ (f i).2 ≠ s ∧ (f i).2 ≠ z := by
    have k := (facts i).2.2.2.2.1
    have m := (facts i).2.2.2.2.2.1
    exact ⟨fun e => k (e.symm ▸ (mem_sel.mp hs).1),fun e => k (e.symm ▸ H.hz),
      fun e => m (e.symm ▸ (mem_sel.mp hs).1),fun e => m (e.symm ▸ H.hz)⟩
  obtain ⟨u,hu,uz,us⟩ := H.spare s
  have sep (i) : (f i).1 ≠ u ∧ (f i).2 ≠ u :=
    ⟨fun e => (facts i).2.2.2.2.1 (e.symm ▸ (mem_sel.mp hu).1),fun e => (facts i).2.2.2.2.2.1 (e.symm ▸ (mem_sel.mp hu).1)⟩
  have l := apart 1 0 (by decide)
  have r := apart 2 1 (by decide)
  have e := apart 2 0 (by decide)
  simp only [Conflict,not_or] at l r e
  have a : Along (0 : Fin 3) 1 := .inl rfl
  have b' : Along (2 : Fin 3) 1 := .inr rfl
  have dif : Port.tint c (f 0) (f 1) ≠ Port.tint c (f 2) (f 1) := by
    intro k
    have := uniq _ _ a _ _ b' k
    omega
  have oa := facts 0
  have ob := facts 2
  apply H.two_arms oa.1 oa.2.2.2.2.1 oa.2.2.2.2.2.2.1 ob.1 ob.2.2.2.2.1
    ob.2.2.2.2.2.2.1 hs hu (large _ (loc 0)) (large _ (loc 2)) (r := (f 1).1)
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,
      List.nodup_nil,and_true]
    exact ⟨⟨l.1,e.1,oa.2.2.1,e.2.1,(away _).1,(away _).2.1,(sep 0).1⟩,
      ⟨r.1,Ne.symm l.2.2.1,r.2.1,(away _).1,(away _).2.1,(sep 1).1⟩,
      ⟨Ne.symm e.2.2.1,ob.2.2.1,(away _).1,(away _).2.1,(sep 2).1⟩,
      ⟨e.2.2.2.1,(away _).2.2.1,(away _).2.2.2,(sep 0).2⟩,
      ⟨(away _).2.2.1,(away _).2.2.2,(sep 2).2⟩,⟨ne,us.symm⟩,uz.symm⟩
  have g1 := free _ (loc 0)
  have g2 := free _ (loc 2)
  have d1 := oa.2.2.2.1
  have d2 := ob.2.2.2.1
  have lv : c (f 0).1 (f 1).1 ∉ J := by rw [H.caps.sym]; exact l.2.2.2.2.2
  have rv := r.2.2.2.2.2
  have other {u v : C} (h : u ∈ J) (k : v ∉ J) : u ≠ v := fun p => k (p ▸ h)
  have orig : [c (f 0).1 (f 1).1,c (f 2).1 (f 1).1,c (f 0).1 (f 0).2,g (f 0).2,
      c (f 2).1 (f 2).2,g (f 2).2].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,
      List.nodup_nil,and_true]
    exact ⟨⟨dif,(other d1 lv).symm,skip _ _ a 0,(other d2 lv).symm,skip _ _ a 2⟩,
      ⟨(other d1 rv).symm,skip _ _ b' 0,(other d2 rv).symm,skip _ _ b' 2⟩,
      ⟨other d1 g1,e.2.2.2.2.1,other d1 g2⟩,
      ⟨(other d2 g1).symm,fun u => (by decide : (0:Fin 3) ≠ 2) (label u)⟩,other d2 g2⟩
  have free1 : c (f 0).1 (f 1).1 ≠ θ := fun e => fresh _ _ a (mem_singleton.mpr e)
  have free2 : c (f 2).1 (f 1).1 ≠ θ := fun e => fresh _ _ b' (mem_singleton.mpr e)
  have free3 : g (f 0).2 ≠ θ := fun e => clean 0 (mem_singleton.mpr e)
  have free4 : g (f 2).2 ≠ θ := fun e => clean 2 (mem_singleton.mpr e)
  have free5 := other d1 live
  have free6 := other d2 live
  simpa only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,
    List.nodup_nil,and_true,free1,free2,free3,free4,free5,free6] using orig

end HubData
end Rainbow.Diamond
