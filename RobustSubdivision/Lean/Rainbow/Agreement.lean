import Rainbow.Twins

/-! A local heavy-row lemma.  A path of length four on three of the
distinguished vertices and a six-cycle on the opposite side suffice.
Otherwise the two colours of a single link force row agreement. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {c : V → V → C} {θ : C} {S X Y U : Finset V} {B : Finset C} {m A : ℕ}
  {x y w v s t r : V}

lemma Link.ne (l : Link c x y w) : x ≠ y :=
  fun e => l.2.2 (congrArg (fun u => c u w) e)

lemma pick_row (h : 4 < U.card) (x w y s : V) :
    ∃ t ∈ U, t ≠ x ∧ t ≠ w ∧ t ≠ y ∧ t ≠ s := by
  have small : ({x,w,y,s} : Finset V).card ≤ 4 :=
    (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
      (Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) _)) _)
  obtain ⟨t,ht,out⟩ := not_subset.mp (show ¬U ⊆ {x,w,y,s} from fun a =>
    not_le_of_gt h ((card_le_card a).trans small))
  exact ⟨t,ht,by simpa using out⟩

def Diff (c : V → V → C) (x v u : V) := v = u ∨ c x u ≠ c v u
def Near (c : V → V → C) (X : Finset V) (x v : V) :=
  8 * count X (Diff c x v) ≤ X.card

lemma near_join (H : Caps c S B m A) (hx : x ∈ S) (xs : X ⊆ nbr c S B x)
    (large : 10^6*m < X.card) (path : Link c x y w) (f : c x w ≠ θ) (g : c y w ≠ θ)
    (see : 4*count X (fun u => ¬ Rich c 50 y u) ≤ X.card)
    (us : U ⊆ S) (many : 4 < U.card) (near : ∀ v ∈ U, Near c X x v) :
    Safe c θ := by
  obtain ⟨s,hs,sx,sw,sy,_⟩ := pick_row many x w y y
  obtain ⟨t,ht,tx,tw,ty,ts⟩ := pick_row many x w y s
  let R (u) := ¬Diff c x s u ∧ ¬Diff c x t u ∧ Rich c 50 x u ∧ Rich c 50 y u
  let T := sel X R
  have small : count X (fun u => ¬Rich c 50 x u) ≤ 5100*m :=
    (csub xs (fun _ _ e => e)).trans (or_self_iff.mp (dichotomy H hx hx))
  have big : 10^5*m < T.card := by
    have rest := (split_count (U := X) R (fun u => Diff c x s u ∨ Diff c x t u ∨
        ¬ Rich c 50 x u ∨ ¬ Rich c 50 y u) (fun u _ => by unfold R;tauto)).trans
      (Nat.add_le_add_left (unions (le_refl _) (unions (le_refl _)
        (unions small (le_refl _)))) _)
    have a := near s hs
    have b := near t ht
    unfold Near at a b
    unfold T
    unfold count at *
    omega
  have ok (u) (hu : u ∈ T) : s ≠ u ∧ c x u = c s u ∧ c x u = c t u ∧
      Rich c 50 x u ∧ Rich c 50 y u := by
    have z : R u := (mem_sel.mp hu).2
    simp only [R,Diff,not_or,ne_eq,not_not] at z
    exact ⟨z.1.1,z.1.2,z.2.1.2,z.2.2⟩
  have pts : [x,w,y,s,t].Nodup := by
    simp [path.1,path.2.1.symm,path.ne,sx.symm,sw.symm,sy.symm,tx.symm,tw.symm,ty.symm,ts.symm]
  refine pair_join H (us hs) path f g pts ?_ big
    (fun u h => (ok _ h).2.2.1.symm.trans (ok _ h).2.1) (fun u h => (ok _ h).2.2.2)
  intro u hu
  obtain ⟨a,_,k⟩ := mem_nbr.mp (xs (mem_sel.mp hu).1)
  exact mem_nbr.mpr ⟨a,(ok _ hu).1,(ok _ hu).2.1 ▸ k⟩

lemma rich_near (H : Caps c S B m A) (hy : y ∈ S) (xs : X ⊆ nbr c S B x)
    (large : 10^6*m < X.card) (near : Near c X x y) :
    4*count X (fun u => ¬ Rich c 50 y u) ≤ X.card := by
  let W := nbr c S B y
  have loss : count X (fun u => u ∈ W ∧ ¬ Rich c 50 y u) ≤ 5100*m :=
    (card_le_card (show sel X (fun u => u ∈ W ∧ ¬ Rich c 50 y u) ⊆
      sel W (fun u => ¬Rich c 50 y u) from fun _ h => mem_sel.mpr (mem_sel.mp h).2)).trans
        (or_self_iff.mp (dichotomy H hy hy))
  have cost : count X (fun u => ¬ Rich c 50 y u) ≤ count X (Diff c x y)+5100*m := by
    apply le_trans _ (unions (le_refl _) loss)
    apply smaller
    intro u hu g
    apply or_iff_not_imp_left.mpr
    intro d
    obtain ⟨su,_,k⟩ := mem_nbr.mp (xs hu)
    exact ⟨mem_nbr.mpr ⟨su,fun e => d (.inl e),
      (not_ne_iff.mp (fun e => d (.inr e)) : c x u = c y u) ▸ k⟩,g⟩
  unfold Near at near
  omega

end Rainbow.Diamond
