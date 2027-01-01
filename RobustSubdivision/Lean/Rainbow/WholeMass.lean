import Rainbow.OutsideMass
import Rainbow.LogBudget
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

lemma oriented_fraction (sym : ∀ x y, c x y = c y x) (small : ∀ i ∈ B, mass c S {i} ≤ 2*m) :
    mass c S B ≤ 4*(oriented c S B m).card := by
  let D := pairs c S B
  let O := oriented c S B m
  let W (i : C) := sel S fun y => tip m < (nbr c S {i} y).card
  have size (i) (hi : i ∈ B) : 2*(W i).card^2 ≤ mass c S {i} := by
    have t : (W i).card * tip m ≤ mass c S {i} :=
      (below (W i) _ (fun _ h => (mem_sel.mp h).2.le)).trans
        (total_rows Subset.rfl (fun _ h => (mem_sel.mp h).1) _)
    have g : (W i).card ≤ Nat.sqrt m+1 := by
      apply le_of_not_gt
      intro no
      have a := Nat.lt_succ_sqrt m
      unfold tip at t
      linarith only [Nat.mul_le_mul_right (Nat.sqrt m+1) no.le,t,a,small i hi]
    unfold tip at t
    linarith only [Nat.mul_le_mul_left (W i).card g,t]
  have cover : D ⊆ O ∪ (O.image Prod.swap ∪ B.biUnion (fun i => W i ×ˢ W i)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,ne,i⟩ := mem_pairs.mp hxy
    by_cases u : (nbr c S {c x y} y).card ≤ tip m
    · exact mem_union_left _ (mem_sel.mpr ⟨hxy,u⟩)
    apply mem_union_right
    by_cases v : (nbr c S {c x y} x).card ≤ tip m
    · refine mem_union_left _ (mem_image.mpr ⟨(y,x),mem_sel.mpr ⟨?_,?_⟩,rfl⟩)
      · exact mem_pairs.mpr ⟨hy,hx,ne.symm,(sym x y) ▸ i⟩
      change (nbr c S {c y x} x).card ≤ tip m
      rwa [sym y x]
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,i,mem_product.mpr
      ⟨mem_sel.mpr ⟨hx,not_le.mp v⟩,mem_sel.mpr ⟨hy,not_le.mp u⟩⟩⟩)
  have bd : 2*(B.biUnion (fun i => W i ×ˢ W i)).card ≤ mass c S B := by
    apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
    rw [mass_sum,mul_sum]
    exact sum_le_sum fun i hi => by simpa [sq] using size i hi
  have t := (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _)) _))
  change D.card ≤ 4*O.card
  change 2*_ ≤ D.card at bd
  omega


namespace HubData
variable (H : HubData c θ S B b A z X)
include H


lemma dark_mass (outY : ∀ y ∈ Y, y ∉ clan c θ S z) (ys : Y ⊆ S) (st : T ⊆ oriented c Y J m)
    (sm : ∀ i ∈ J, mass c S {i} ≤ 2*m) (lt : m+1 < (group c θ S X z).card/8) :
    count T (fun r => Dark c X r.1) ≤ S.card*(labelCost*tip m+levy A X.card) := by
  have mb : m ≤ b := by have := H.enough;omega
  have read (r) (hr : r ∈ T) := rec_mem st hr
  have within (r) (hr : r ∈ T) := ys (read _ hr).2.1
  rw [← Nat.mul_one (count T _)]
  apply via Prod.snd _ S within
  intro y hy
  rw [mul_one]
  let W := sel T fun r => Dark c X r.1 ∧ r.2 = y
  let U := W.image Prod.fst
  have mon : W.card ≤ U.card := by
    exact (card_image_of_injOn (f := Prod.fst) (s := W)
      (fun _ h _ g e => Prod.ext e ((mem_sel.mp h).2.2.trans (mem_sel.mp g).2.2.symm))).ge
  have inf (x) (hx : x ∈ U) : x ∈ Y ∧ y ≠ x ∧ c y x ∈ J ∧ Dark c X x ∧
      (nbr c Y {c y x} y).card ≤ tip m := by
    obtain ⟨⟨u,v⟩,h,e⟩ := mem_image.mp hx
    change u = x at e
    subst u
    obtain ⟨h,l,a⟩ := mem_sel.mp h
    change v = y at a
    subst v
    obtain ⟨s,_,k,col⟩ := read _ h
    refine ⟨s,k.symm,(H.caps.sym _ _) ▸ col,l,?_⟩
    rw [H.caps.sym y]
    exact (mem_sel.mp (st h)).2
  rcases U.eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e,card_empty] at mon
    change W.card ≤ _
    omega
  obtain ⟨q,hq,_⟩ := mem_image.mp hx
  have vy : y ∈ Y := (mem_sel.mp hq).2.2 ▸ (read _ (mem_sel.mp hq).1).2.1
  have out := outY _ vy
  apply mon.trans
  apply H.dark_charge hy out (fun v hv => ys (inf v hv).1) mb sm
  · exact fun v h => ⟨(inf v h).2.1,(inf v h).2.2.1,(inf v h).2.2.2.1⟩
  intro i _
  rcases (sel U fun v => c y v = i).eq_empty_or_nonempty with nil|⟨v,hv⟩
  · simp only [count,nil,card_empty,Nat.zero_le]
  obtain ⟨u,rfl⟩ := mem_sel.mp hv
  apply le_trans _ (inf _ u).2.2.2.2
  apply card_le_card
  intro r hr
  obtain ⟨a,l⟩ := mem_sel.mp hr
  exact mem_nbr.mpr ⟨(inf _ a).1,(inf _ a).2.1,mem_singleton.mpr l⟩

lemma combined (live : θ ∉ J) (sm : ∀ i ∈ J, mass c S {i} ≤ 2*m) (lt : m+1 < (group c θ S X z).card/8)
    (ld : m ≤ rad A) :
    mass c S J ≤ 900000*A+64*S.card*(A/X.card+1)+
      4*(S.card*(labelCost*tip m+levy A X.card)+
        (10^12*(basis m A (cutoff A)+S.card*(A/X.card+1))+
          blockCost*(num S.card*basis m A (cutoff A)+10000*S.card*tip m))) := by
  obtain ⟨Y,ys,outY,K,drop⟩ := H.trim live sm lt ld
  let T := oriented c Y J m
  let U := sel T (fun r => Calm c X r.1)
  let F := sel U (fun r => ¬ Served c θ S X z r.2)
  let G := sel U (fun r => Served c θ S X z r.2)
  have ut : U ⊆ T := fun _ h => (mem_sel.mp h).1
  have split : U.card ≤ F.card+G.card :=
    split_count _ _ (fun _ _ => (em _).symm)
  have mass : mass c Y J ≤ 4*T.card := by
    exact oriented_fraction K.sym K.small
  have price : T.card ≤ S.card*(labelCost*tip m+levy A X.card)+U.card :=
    (split_count (U := T) (fun r => Dark c X r.1) (fun r => Calm c X r.1)
      (fun _ _ => em _)).trans (Nat.add_le_add_right (H.dark_mass outY ys Subset.rfl sm lt) _)
  have facts (r) (hr : r ∈ U) :
      r.1 ∈ S ∧ r.2 ∈ S ∧ r.1 ≠ r.2 ∧ c r.1 r.2 ∈ J ∧
      r.1 ∉ clan c θ S z ∧ r.2 ∉ clan c θ S z ∧ Calm c X r.1 := by
    obtain ⟨a,b,n,g⟩ := rec_mem (show T ⊆ oriented c Y J m from Subset.rfl) (ut hr)
    exact ⟨ys a,ys b,n,g,outY _ a,outY _ b,(mem_sel.mp hr).2⟩
  have f : F.card ≤ 10^12*(basis m A (cutoff A)+S.card*(A/X.card+1)) := by
    apply H.outside_mass live K ys (by have := H.enough;omega) sm (fun _ h => ut (mem_sel.mp h).1)
    intro r h
    obtain ⟨a,b,n,g,p,q,v⟩ := facts r (mem_sel.mp h).1
    exact ⟨a,b,n,g,p,q,v,(mem_sel.mp h).2⟩
  have g : G.card ≤ blockCost*(num S.card*basis m A (cutoff A)+10000*S.card*tip m) := by
    have gt : G ⊆ T := fun _ h => ut (mem_sel.mp h).1
    have reach (r) (hr : r ∈ G) : Served c θ S X z r.1 ∧ Served c θ S X z r.2 := by
      obtain ⟨a,_,_,_,p,_,v⟩ := facts r (mem_sel.mp hr).1
      exact ⟨Classical.byContradiction (fun n => v (H.is_dark a p n)),(mem_sel.mp hr).2⟩
    obtain ⟨v,hv,ne,_⟩ := H.spare z
    let f : Bool → V := fun i => if i then v else z
    have inj : Function.Injective f := by
      rintro (_|_) (_|_) e <;> first | rfl | exact (ne e).elim | exact (ne e.symm).elim
    have both (x) (h : Served c θ S X z x) : Ready c f x := by
      rintro (_|_)
      · exact h _ H.bz
      exact h _ hv
    apply (all_bands K live gt inj (fun r hr =>
      ⟨both _ (reach r hr).1,both _ (reach r hr).2⟩) H.no).trans
    have num : Nat.log 2 Y.card+1 ≤ Nat.log 2 S.card+1 :=
      Nat.add_le_add_right (Nat.log_mono_right (card_le_card ys)) _
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ num)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card ys))))
  linarith only [f,g,split,price,mass,drop]

end HubData
end Rainbow.Diamond

