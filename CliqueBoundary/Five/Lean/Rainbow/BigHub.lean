import Rainbow.Twins
/-! K₅ with a separate middle vertex on each edge. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Pent
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {T U : Finset (V × V)} {z : V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}

variable {x y w s v : V} {J : Finset C} {b : ℕ}


structure HubData (c : V → V → C) (S : Finset V) (B : Finset C) (b A : ℕ)
    (z : V) (X : Finset V) : Prop where
  caps : Caps c S B b A
  root : z ∈ S
  mask : X = nbr c S B z
  huge : 10^12*b < X.card
  total : 5*b^2 < (clan c S z).card*X.card
  short : S.card ≤ A
  no : ¬Graph.Copy c univ Target

namespace HubData
variable (H : HubData c S B b A z X)
include H

lemma hz : z ∈ clan c S z := mem_sel.mpr ⟨H.root,Same.refl _⟩
lemma sub : X ⊆ S := fun _ h => (mem_nbr.mp (H.mask ▸ h : _ ∈ nbr c S B z)).1
lemma numZ : 5 < (clan c S z).card := by
  by_contra! low
  have a : X.card ≤ b^2 := (card_le_card H.sub).trans (H.short.trans H.caps.sq)
  exact not_le_of_gt H.total (Nat.mul_le_mul low a)
lemma widthZ : (clan c S z).card ≤ b+1 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card from lt_of_le_of_lt (Nat.zero_le _) H.huge)
  obtain ⟨xs,ne,k⟩ := mem_nbr.mp (H.mask ▸ hx : x ∈ nbr c S B z)
  exact (class_degree H.caps.sym H.hz xs ne).trans
    (Nat.add_le_add_right (degree_bound H.caps.sym xs (H.caps.small _ k)) _)

lemma spare (w : V) : ∃ s ∈ clan c S z, s ≠ z ∧ s ≠ w := by
  have n : ¬ clan c S z ⊆ ({z,w} : Finset V) := by
    intro h
    have l := (card_le_card h).trans (card_insert_le _ _)
    rw [card_singleton] at l
    exact not_le_of_gt H.numZ (by omega)
  obtain ⟨s,m,g⟩ := not_subset.mp n
  exact ⟨s,m,by simpa using g⟩

lemma few (xs : x ∈ S) (out : x ∉ clan c S z) :
    count X (Rich c 40 x) ≤ 2*10^6*b := by
  obtain ⟨w,path⟩ := not_same (show ¬Same c z x from fun m => out (mem_sel.mpr ⟨xs,m⟩))
  obtain ⟨s,hs,sz,sw⟩ := H.spare w
  have sx : s ≠ x := fun h => out (h ▸ hs)
  have low : count X (fun u => ¬ Rich c 40 z u) ≤ 4100*b := by
    rw [H.mask]
    exact or_self_iff.mp (dichotomy H.caps H.root H.root)
  let U := sel X (Rich c 40 x)
  let T := sel U fun u => Rich c 40 z u ∧ u ≠ s
  have us : U ⊆ X := fun _ h => (mem_sel.mp h).1
  have cost : U.card ≤ T.card+(4100*b+1) := by
    have miss : count U (fun u => u = s) ≤ 1 := card_le_one.mpr fun _ h _ k =>
      (mem_sel.mp h).2.trans (mem_sel.mp k).2.symm
    exact (split_count (fun u => Rich c 40 z u ∧ u ≠ s)
      (fun u => ¬ Rich c 40 z u ∨ u = s) (fun _ _ => by tauto)).trans
        (Nat.add_le_add_left (unions ((csub us (fun _ _ h => h)).trans low) miss) _)
  by_contra! e
  change 2*10^6*b < U.card at e
  have bp := H.caps.pos
  have size : 10^6*b < T.card := by omega
  apply H.no
  apply fork H.caps (mem_sel.mp hs).1 path sz sx sw _ size
    (fun _ h => ⟨(mem_sel.mp h).2.1,(mem_sel.mp (mem_sel.mp h).1).2⟩)
  intro y h
  obtain ⟨u,_,ne⟩ := mem_sel.mp h
  obtain ⟨ys,zy,col⟩ := mem_nbr.mp (H.mask ▸ us u : y ∈ nbr c S B z)
  exact mem_nbr.mpr ⟨ys,ne.symm,(mem_sel.mp hs).2 y zy ne.symm ▸ col⟩

lemma small (xs : x ∈ S) (out : x ∉ clan c S z) :
    count X (fun w => w ∈ nbr c S B x) ≤ 3*10^6*b := by
  have low := or_self_iff.mp (dichotomy H.caps xs xs)
  let T := sel X fun w => w ∈ nbr c S B x
  have sub : T ⊆ X := fun _ h => (mem_sel.mp h).1
  have su : T ⊆ nbr c S B x := fun _ h => (mem_sel.mp h).2
  have f := (split_count (U := T) (Rich c 40 x) (fun w => ¬Rich c 40 x w)
    (fun _ _ => em _)).trans (Nat.add_le_add
      ((csub sub (fun _ _ a => a)).trans (H.few xs out))
      ((csub su (fun _ _ a => a)).trans low))
  change T.card ≤ _
  omega

lemma by_z (v) : count X (fun w => c z w = v) ≤ b := by
  by_cases small : v ∈ B
  · apply le_trans _ (degree_bound H.caps.sym H.root (H.caps.small v small))
    apply card_le_card
    intro w h
    obtain ⟨hw,e⟩ := mem_sel.mp h
    obtain ⟨hs,n,_⟩ := mem_nbr.mp (H.mask ▸ hw : w ∈ nbr c S B z)
    exact mem_nbr.mpr ⟨hs,n,mem_singleton.mpr e⟩
  have nil : sel X (fun w => c z w = v) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro w h
    obtain ⟨hw,e⟩ := mem_sel.mp h
    exact small (e ▸ (mem_nbr.mp (H.mask ▸ hw : w ∈ nbr c S B z)).2.2)
  simp only [count,nil,card_empty,Nat.zero_le]

lemma dominant (xs : x ∈ S) (out : x ∉ clan c S z) (poor : ¬Rich c 40 z x) :
    ∃ i, X.card ≤ 100*count X (fun t => c x t = i) := by
  obtain ⟨O⟩ := off_rich c S 40
  let F := O.L z x
  have size : F.card ≤ 40 := O.size _ H.root _ xs
  have price : count X (fun t => c z t ∈ F) ≤ 40*b :=
    (by_label X F _ (c z) b (fun _ _ h => h)
      (fun i _ => (smaller (fun _ _ e => e.2)).trans (H.by_z i))).trans
        (Nat.mul_le_mul_right _ size)
  by_contra! bad
  have fee : count X (fun t => c x t ∈ F) ≤ 40*(X.card/100) :=
    (by_label X F _ (c x) (X.card/100) (fun _ _ h => h)
      (fun i _ => (smaller (fun _ _ e => e.2)).trans (by have := bad i;omega))).trans
        (Nat.mul_le_mul_right _ size)
  have l : count X (fun t => x = t) ≤ 1 :=
    card_le_one.mpr fun _ h _ k => (mem_sel.mp h).2.symm.trans (mem_sel.mp k).2
  have all : X.card ≤ 1+(3*10^6*b+(40*b+40*(X.card/100))) := by
    have g := unions l (unions (H.small xs out) (unions price fee))
    apply le_trans _ g
    apply le_of_eq
    symm
    apply all_count
    intro t ht
    obtain ⟨ts,nt,u⟩ := mem_nbr.mp (H.mask ▸ ht : t ∈ nbr c S B z)
    by_cases a : x = t
    · exact .inl a
    rcases O.hit _ H.root _ xs poor _ ts nt a with e|e
    · exact .inr (.inl (mem_nbr.mpr ⟨ts,a,e ▸ u⟩))
    exact .inr (.inr e)
  have h := H.huge
  have p := H.caps.pos
  omega

end HubData
end Rainbow.Pent
