import Rainbow.ClipTip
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

variable {P : Finset V} {F : Finset C} {i : C}

def Calm (c : V → V → C) (X : Finset V) (v : V) := ¬ Dark c X v

def Eligible (c : V → V → C) (z x w : V) (P : Finset V) (F : Finset C) :=
  Rich c 50 z w ∧ w ∉ P ∧ c z w ∉ F ∧ c x w ∉ F ∧ c x w ≠ c z w

def BadPair (c : V → V → C) (z x w t : V) :=
  c w t = c z w ∨ c z t = c x w

namespace HubData
variable (H : HubData c θ S B b A z X)
include H

lemma many_clean (xs : x ∈ S) (out : x ∉ clan c θ S z) (calm : Calm c X x)
    (p : P.card ≤ 50) (f : F.card ≤ 50) (freq : X.card ≤ 100*count X (fun w => c y w = i)) :
    ∃ Y ⊆ X, X.card ≤ 200*Y.card ∧ ∀ w ∈ Y, c y w = i ∧ Eligible c z x w P F := by
  let K := sel X (fun w => c y w = i)
  let Y := sel K (fun w => Eligible c z x w P F)
  have kx : K ⊆ X := fun _ h => (mem_sel.mp h).1
  have thin : count K (fun w => ¬Rich c 50 z w) ≤ 5100*b := by
    apply le_trans (csub kx (fun _ _ a => a))
    apply le_trans (csub H.mask (fun _ _ h => h))
    exact or_self_iff.mp (dichotomy H.caps H.root H.root)
  have pts : count K (fun w => w ∈ P) ≤ 50 :=
    (card_le_card fun _ h => (mem_sel.mp h).2).trans p
  have ink : count K (fun w => c z w ∈ F) ≤ 50*b :=
    (by_label K F _ (c z) b (fun _ _ h => h)
      (fun v _ => (csub kx (fun _ _ e => e.2)).trans (H.by_z v))).trans
        (Nat.mul_le_mul_right _ f)
  have lim (v) : count X (fun w => c x w = v) ≤ 10*scale X+1 :=
    (line_size ..).trans (Nat.add_le_add_right
      (le_of_not_gt (fun a => calm ⟨v,a⟩)) 1)
  have mark : count K (fun w => c x w ∈ F) ≤ 50*(10*scale X+1) :=
    (by_label K F _ (c x) _ (fun _ _ h => h)
      (fun v _ => (csub kx (fun _ _ e => e.2)).trans (lim v))).trans
        (Nat.mul_le_mul_right _ f)
  have tie : count K (fun w => c x w = c z w) ≤ 1+3*10^6*b := by
    have rep : count X (fun w => x = w) ≤ 1 :=
      card_le_one.mpr fun _ h _ k => (mem_sel.mp h).2.symm.trans (mem_sel.mp k).2
    apply le_trans _ (unions rep (H.small xs out))
    apply csub kx
    intro w hw e
    have a := mem_nbr.mp (H.mask (kx hw))
    exact or_iff_not_imp_left.mpr (fun u => mem_nbr.mpr ⟨a.1,u,e.symm ▸ a.2.2⟩)
  have lose := unions thin (unions pts (unions ink (unions mark tie)))
  let bad (w) := ¬Rich c 50 z w ∨ w ∈ P ∨ c z w ∈ F ∨ c x w ∈ F ∨ c x w = c z w
  have low := (split_count (U := K) (fun w => Eligible c z x w P F) bad
    (fun _ _ => by unfold bad Eligible;tauto)).trans (Nat.add_le_add_left lose _)
  refine ⟨Y,fun _ e => kx (mem_sel.mp e).1,?_,fun _ e =>
    ⟨(mem_sel.mp (mem_sel.mp e).1).2,(mem_sel.mp e).2⟩⟩
  change K.card ≤ Y.card+(5100*b+(50+(50*b+(50*(10*scale X+1)+(1+3*10^6*b))))) at low
  have h := H.huge
  have bp := H.caps.pos
  change _ ≤ 100*K.card at freq
  unfold scale at low
  omega

lemma choose_pair (calm : Calm c X x) (sub : Y ⊆ X) (size : X.card ≤ 200*Y.card)
    (fc : F.card ≤ 50) :
    ∃ w ∈ Y, ∃ t ∈ Y, w ≠ t ∧ c w t ∉ F ∧
      ¬BadPair c z x w t ∧ ¬BadPair c z x t w ∧ c w t ≠ c x t := by
  have ys := sub.trans H.sub
  have each (w) (hw : w ∈ Y) : count Y (BadPair c z x w) ≤ 2*b+1 := by
    have s := mem_nbr.mp (H.mask (sub hw))
    have e : count Y (fun t => c w t = c z w) ≤ b+1 :=
      (csub ys (fun _ _ h => h)).trans ((line_size ..).trans (Nat.add_le_add_right
        (degree_bound H.caps.sym s.1 (H.caps.small _ s.2.2)) 1))
    have g : count Y (fun t => c z t = c x w) ≤ b :=
      (csub sub (fun _ _ h => h)).trans (H.by_z _)
    exact (unions e g).trans (by omega)
  have price := times Y _ each
  have diff (w) (_ : w ∈ Y) :
      count Y (fun t => w = t ∨ c x t = c x w) ≤ 1+(10*scale X+1) := by
    apply unions
    · exact card_le_one.mpr fun _ h _ k => (mem_sel.mp h).2.symm.trans (mem_sel.mp k).2
    exact (csub sub (fun _ _ h => h)).trans ((line_size ..).trans
      (Nat.add_le_add_right (le_of_not_gt fun e => calm ⟨_,e⟩) 1))
  have all : ∃ w ∈ Y, ∃ t ∈ Y, w ≠ t ∧ c w t ∉ F ∧
      ¬BadPair c z x w t ∧ ¬BadPair c z x t w ∧ c x t ≠ c x w := by
    by_contra! no
    have row (w) (hw : w ∈ Y) : Y.card ≤ count Y (BadPair c z x w) +
        (count Y (fun t => BadPair c z x t w) + ((nbr c Y F w).card + (1+(10*scale X+1)))) := by
      have r : count Y (fun t => w ≠ t ∧ c w t ∈ F) ≤ (nbr c Y F w).card :=
        card_le_card fun _ h => mem_nbr.mpr (mem_sel.mp h)
      apply le_trans _ (unions (le_refl (count Y (BadPair c z x w)))
        (unions (le_refl (count Y (fun t => BadPair c z x t w))) (unions r (diff w hw))))
      apply le_of_eq
      symm
      apply all_count
      intro t ht
      by_cases a : BadPair c z x w t
      · exact .inl a
      by_cases e : BadPair c z x t w
      · exact .inr (.inl e)
      refine .inr (.inr ?_)
      by_cases v : w = t
      · exact .inr (.inl v)
      by_cases b : c w t ∈ F
      · exact .inl ⟨v,b⟩
      exact .inr (.inr (no w hw t ht v b a e))
    have u := below _ _ row
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← swap_count Y Y (BadPair c z x),
        ← mass_rows,sum_const,smul_eq_mul] at u
    have fee := (mass_mono ys (Subset.refl F)).trans ((mass_bound c S F A
      (fun i _ => H.caps.all i)).trans (Nat.mul_le_mul_right _ fc))
    have h := H.huge
    have p := H.caps.pos
    have sz : 100*b+10*(10*scale X+2) ≤ Y.card := by unfold scale;omega
    have l : 100*b ≤ Y.card := by omega
    linarith only [Nat.mul_le_mul_right Y.card sz,Nat.mul_le_mul_right b l,
      fee,H.caps.sq,price,u,Nat.pow_pos p (n := 2),Nat.zero_le (Y.card*scale X),Nat.zero_le Y.card]
  obtain ⟨w,hw,t,ht,v,f,r,k,a⟩ := all
  by_cases eq : c w t = c x t
  · exact ⟨t,ht,w,hw,Ne.symm v,by rwa [H.caps.sym],k,r,
      by rw [H.caps.sym,eq];exact a⟩
  exact ⟨w,hw,t,ht,v,f,r,k,eq⟩

end HubData
end Rainbow.Diamond
