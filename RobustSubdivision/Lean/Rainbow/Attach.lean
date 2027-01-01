import Rainbow.Selector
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


lemma attach (xs : x ∈ S) (out : x ∉ clan c θ S z) (calm : Calm c X x)
    (scl : s ∈ bench c θ S X z) (P : List V) (F : List C)
    (_ps : s ∈ P) (pp : P.Nodup) (ff : F.Nodup)
    (p : P.length ≤ 50) (f : F.length ≤ 50) {i : C}
    (freq : X.card ≤ 100 * count X (fun w => c y w = i)) :
    ∃ w t, Served c θ S X z w ∧ c y w = i ∧ (w :: t :: P).Nodup ∧
      (c w t :: c x t :: c w s :: F).Nodup := by
  have cap : F.toFinset.card ≤ 50 := (List.toFinset_card_le F).trans f
  obtain ⟨Y,sub,big,ok⟩ := H.many_clean xs out calm ((List.toFinset_card_le P).trans p) cap freq
  obtain ⟨w,hw,t,ht,ne,free,a,b',d⟩ := H.choose_pair calm sub big cap
  obtain ⟨e,_,u,v,_,_⟩ := ok w hw
  obtain ⟨_,_,u',_,k,_⟩ := ok t ht
  have wn : w ∉ P := fun q => u (List.mem_toFinset.mpr q)
  have tn : t ∉ P := fun q => u' (List.mem_toFinset.mpr q)
  have hwx := sub hw
  have eq : c w s = c z w := (H.caps.sym w s).trans
    ((mem_sel.mp scl).2 w hwx).1
  have diff : c w t ≠ c z w := fun q => a (.inl q)
  have mix : c x t ≠ c z w := fun q => b' (.inr q.symm)
  refine ⟨w,t,fun v hv => ((mem_sel.mp hv).2 w hwx).2,e,by simp [pp,wn,tn,ne],?_⟩
  rw [eq]
  have l := mt List.mem_toFinset.mpr free
  have r := mt List.mem_toFinset.mpr v
  have q := mt List.mem_toFinset.mpr k
  simp [l,r,q,ff,d,diff,mix]

set_option maxHeartbeats 1000000 in
lemma two_arms {x₁ x₂ y₁ y₂ r z' : V} {i j : C}
    (xs : x₁ ∈ S) (out : x₁ ∉ clan c θ S z) (calm : Calm c X x₁)
    (ys : x₂ ∈ S) (out' : x₂ ∉ clan c θ S z) (calm' : Calm c X x₂)
    (scl : s ∈ bench c θ S X z)
    (second : z' ∈ bench c θ S X z)
    (one : X.card ≤ 100 * count X (fun w => c y₁ w = i))
    (two : X.card ≤ 100 * count X (fun w => c y₂ w = j))
    (pts : [x₁,r,x₂,y₁,y₂,s,z,z'].Nodup)
    (cls : [c x₁ r,c x₂ r,c x₁ y₁,i,c x₂ y₂,j,θ].Nodup) : False := by
  obtain ⟨w₁,t₁,h₁,e₁,p₁,f₁⟩ := H.attach ys out' calm' scl _ _ (by simp) pts cls
    (by simp) (by simp) one
  obtain ⟨w₂,t₂,h₂,e₂,p₂,f₂⟩ := H.attach xs out calm scl _ _ (by simp) p₁ f₁
    (by simp) (by simp) two
  have rx := Classical.byContradiction (fun h => calm (H.is_dark xs out h))
  have ry := Classical.byContradiction (fun h => calm' (H.is_dark ys out' h))
  apply H.no
  apply outer_finish H.caps.sym (rx _ H.bz) (ry _ H.bz) (h₁ _ H.bz) (h₂ _ H.bz)
    (rx _ second) (ry _ second) (h₁ _ second) (h₂ _ second) p₂
  rw [e₁,e₂]
  exact (List.nodup_append_comm (l₁ := [θ])
    (l₂ := [c w₂ t₂,c x₁ t₂,c w₂ s,c w₁ t₁,c x₂ t₁,c w₁ s,
      c x₁ r,c x₂ r,c x₁ y₁,i,c x₂ y₂,j])).mpr f₂

end HubData
end Rainbow.Diamond
