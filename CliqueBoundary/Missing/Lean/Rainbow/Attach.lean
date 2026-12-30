import Rainbow.Selector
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

namespace HubData
variable (H : HubData c S B b A z X)
include H


lemma attach (xs : x ∈ S) (out : x ∉ clan c S z) (calm : Calm c X x)
    (scl : s ∈ clan c S z) (P : List V) (F : List C)
    (ps : s ∈ P) (pp : P.Nodup) (ff : F.Nodup)
    (p : P.length ≤ 50) (f : F.length ≤ 50) {i : C}
    (freq : X.card ≤ 100 * count X (fun w => c y w = i)) :
    ∃ w t, Rich c 50 z w ∧ c y w = i ∧ (w :: t :: P).Nodup ∧
      (c w t :: c x t :: c w s :: F).Nodup := by
  have cap : F.toFinset.card ≤ 50 := (List.toFinset_card_le F).trans f
  obtain ⟨Y,sub,big,ok⟩ := H.many_clean xs out calm ((List.toFinset_card_le P).trans p) cap freq
  obtain ⟨w,hw,t,ht,ne,free,a,b',d⟩ := H.choose_pair calm sub big cap
  obtain ⟨e,h,u,v,_,_⟩ := ok w hw
  obtain ⟨_,_,u',_,k,_⟩ := ok t ht
  have wn : w ∉ P := fun q => u (List.mem_toFinset.mpr q)
  have tn : t ∉ P := fun q => u' (List.mem_toFinset.mpr q)
  have sw : s ≠ w := fun q => wn (q ▸ ps)
  have eq : c w s = c z w := (H.caps.sym w s).trans
    ((mem_sel.mp scl).2 w (distinct h) sw).symm
  have diff : c w t ≠ c z w := fun q => a (.inl q)
  have mix : c x t ≠ c z w := fun q => b' (.inr q.symm)
  refine ⟨w,t,h,e,by simp [pp,wn,tn,ne],?_⟩
  rw [eq]
  have l := mt List.mem_toFinset.mpr free
  have r := mt List.mem_toFinset.mpr v
  have q := mt List.mem_toFinset.mpr k
  simp [l,r,q,ff,d,diff,mix]

set_option maxHeartbeats 1000000 in
lemma two_arms {x₁ x₂ y₁ y₂ r z' : V} {i j : C}
    (xs : x₁ ∈ S) (out : x₁ ∉ clan c S z) (calm : Calm c X x₁)
    (ys : x₂ ∈ S) (out' : x₂ ∉ clan c S z) (calm' : Calm c X x₂)
    (scl : s ∈ clan c S z)
    (second : z' ∈ clan c S z)
    (one : X.card ≤ 100 * count X (fun w => c y₁ w = i))
    (two : X.card ≤ 100 * count X (fun w => c y₂ w = j))
    (pts : [x₁,r,x₂,y₁,y₂,s,z,z'].Nodup)
    (cls : [c x₁ r,c x₂ r,c x₁ y₁,i,c x₂ y₂,j].Nodup) : False := by
  obtain ⟨w₁,t₁,h₁,e₁,p₁,f₁⟩ := H.attach ys out' calm' scl _ _ (by simp) pts cls
    (by simp) (by simp) one
  obtain ⟨w₂,t₂,h₂,e₂,p₂,f₂⟩ := H.attach xs out calm scl _ _ (by simp) p₁ f₁
    (by simp) (by simp) two
  have rx := Classical.byContradiction (fun h => calm (H.is_dark xs out h))
  have ry := Classical.byContradiction (fun h => calm' (H.is_dark ys out' h))
  apply H.no
  have move {v : V} (g : Rich c 50 z v) := (mem_sel.mp second).2.move H.caps.sym g
  apply outer_finish H.caps.sym rx ry h₁ h₂ (move rx) (move ry) (move h₁) (move h₂) p₂
  rw [e₁,e₂]
  exact f₂

end HubData
end Rainbow.Diamond
