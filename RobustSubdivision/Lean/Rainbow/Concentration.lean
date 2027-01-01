import Rainbow.Agreement

/-! At either scale high degree forces agreement on most selected columns. The bound
depends on the sum of the degrees, not the number of high rows. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {c : V → V → C} {θ : C} {S X Y U : Finset V} {B : Finset C} {m A : ℕ}
  {x y w v s t r : V}

variable {R : V → Finset V}
def Reserve (c : V → V → C) (S : Finset V) (B : Finset C) (m : ℕ) (Y : Finset V) :=
  ∀ w r : V, ∃ s ∈ S, s ∉ Y ∧ s ≠ w ∧ s ≠ r ∧ 10^6*m < (nbr c S B s).card ∧
    ∀ x ∈ Y, Sees c S B m s x

lemma reserve_high (part : ∀ x, R x ⊆ nbr c S B x) (H : Caps c S B m A) (short : S.card ≤ A) (sub : X ⊆ S)
    (large : ∀ x ∈ X, 10^6*m < (R x).card)
    (total : 100000*m^2 < ∑ x ∈ X, (R x).card) :
    ∃ Y ⊆ X, 1000*m^2 < (∑ x ∈ Y, (R x).card) ∧ Reserve c S B m Y := by
  obtain ⟨s,hs,D,dx,sd,ld,vs⟩ := heavy_row (q := 20000) part H short sub (by omega)
  obtain ⟨t,ht,G,gd,tg,lg,vt⟩ := heavy_row (q := 5000) part H short (dx.trans sub) (by omega)
  obtain ⟨u,hu,Y,yg,uy,ly,vu⟩ := heavy_row (q := 1000) part H short (gd.trans (dx.trans sub)) (by omega)
  have st : s ≠ t := fun e => sd (e.symm ▸ ht)
  have su : s ≠ u := fun e => sd (e.symm ▸ gd hu)
  have tu : t ≠ u := fun e => tg (e.symm ▸ hu)
  refine ⟨Y,yg.trans (gd.trans dx),ly,?_⟩
  have up (x) (hx : x ∈ X) := (large _ hx).trans_le (card_le_card (part x))
  intro w r
  by_cases a : s ≠ w ∧ s ≠ r
  · exact ⟨s,sub hs,fun e => sd (gd (yg e)),a.1,a.2,up _ hs,fun x hx => vs x (gd (yg hx))⟩
  by_cases b : t ≠ w ∧ t ≠ r
  · exact ⟨t,sub (dx ht),fun e => tg (yg e),b.1,b.2,up _ (dx ht),fun x hx => vt x (yg hx)⟩
  have d : u ≠ w ∧ u ≠ r := by
    by_cases sw : s = w
    · have tr : t = r := by_contra fun h => b ⟨fun e => st (sw.trans e.symm),h⟩
      exact ⟨fun e => su (sw.trans e.symm),fun e => tu (tr.trans e.symm)⟩
    have sr : s = r := by_contra fun h => a ⟨sw,h⟩
    have tw : t = w := by_contra fun h => b ⟨h,fun e => st (sr.trans e.symm)⟩
    exact ⟨fun e => tu (tw.trans e.symm),fun e => su (sr.trans e.symm)⟩
  exact ⟨u,sub (dx (gd hu)),uy,d.1,d.2,up _ (dx (gd hu)),vu⟩

lemma block (H : Caps c S B m A) (no : ¬Safe c θ)
    (sp : Reserve c S B m Y) (hx : x ∈ Y) (hy : y ∈ Y) (hv : v ∈ Y)
    (l : Link c x y w) (f : c x w ≠ θ) (g : c y w ≠ θ) (vx : v ≠ x) (vy : v ≠ y) (vw : v ≠ w)
    (jr : x ≠ r) (yr : y ≠ r) (wr : w ≠ r) (vr : v ≠ r)
    (a : c x r ∉ ({θ,c x w,c y w} : Finset C)) (b : c v r ∉ ({θ,c x w,c y w} : Finset C)) :
    c x r = c v r := by
  by_contra diff
  obtain ⟨s,hs,out,sw,sr,large,see⟩ := sp w r
  have sx : x ≠ s := fun e => out (e ▸ hx)
  have sy : y ≠ s := fun e => out (e ▸ hy)
  have sv : v ≠ s := fun e => out (e ▸ hv)
  let R (u) := Rich c 50 x u ∧ Rich c 50 y u ∧ Rich c 50 v u
  let Z := nbr c S B s
  have size : 10^5*m < (sel Z R).card := by
    have cost := (split_count R (fun u => ¬Rich c 50 x u ∨ ¬Rich c 50 y u ∨ ¬Rich c 50 v u)
      (U := Z) (fun _ _ => by unfold R;tauto)).trans
        (Nat.add_le_add_left (unions (see _ hx) (unions (see _ hy) (see _ hv))) _)
    unfold count at cost
    change _ < Z.card at large
    omega
  have pts : [x,w,y,r,v,s].Nodup := by
    simp [l.1,l.2.1.symm,l.ne,vx.symm,vy.symm,vw.symm,jr,yr,wr,vr.symm,sx,sy,sv,sw.symm,sr.symm]
  have cls : [θ,c x w,c y w,c x r,c v r].Nodup := by
    simp only [mem_insert,mem_singleton,not_or,← ne_eq] at a b
    simp [l.2.2,f.symm,g.symm,a.1.symm,a.2.1.symm,a.2.2.symm,
      b.1.symm,b.2.1.symm,b.2.2.symm,diff]
  exact no (three_join H hs pts cls (fun _ h => (mem_sel.mp h).1) size (fun _ h => (mem_sel.mp h).2))

lemma near_rows (H : Caps c S B m A) (live : θ ∉ B) (no : ¬Safe c θ)
    (sub : Y ⊆ S) (sp : Reserve c S B m Y) (hx : x ∈ Y)
    (part : X ⊆ nbr c S B x) (large : 10^6*m < X.card)
    (prod : 1000*m^2 < Y.card*X.card) (short : S.card ≤ A) :
    ∃ U ⊆ Y, 400*m^2 < U.card*X.card ∧ 4 < U.card ∧ ∀ v ∈ U, Near c X x v := by
  have choice : ∃ (P : Finset V) (F : Finset C), P.card ≤ 3 ∧ F.card ≤ 3 ∧
      ∀ v ∈ Y, v ∉ P → ∀ r ∈ X, r ∉ P → v ≠ r →
        c x r ∉ F → c v r ∉ F → c x r = c v r := by
    by_cases h : ∀ y ∈ Y, Mute c θ x y
    · refine ⟨∅,{θ},by simp,by simp,fun v hv _ r hr _ ne _ f =>
        h v hv r (mem_nbr.mp (part hr)).2.1 ne ?_ (fun e => f (mem_singleton.mpr e))⟩
      exact fun e => live (e ▸ (mem_nbr.mp (part hr)).2.2)
    push_neg at h
    obtain ⟨y,hy,l⟩ := h
    obtain ⟨w,p,f,g⟩ := speak l
    refine ⟨{x,y,w},{θ,c x w,c y w},(card_insert_le ..).trans
      (Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) _),
      (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) _),?_⟩
    intro v hv vv r hr rr ne
    simp only [mem_insert,mem_singleton,not_or,← ne_eq] at vv rr
    exact block H no sp hx hy hv p f g vv.1 vv.2.1 vv.2.2
      (mem_nbr.mp (part hr)).2.1 rr.2.1.symm rr.2.2.symm ne
  obtain ⟨P,F,pp,ff,agree⟩ := choice
  let D := Y \ P
  let Z := sel D fun v => ¬Near c X x v
  let U := D \ Z
  have us : U ⊆ Y := sdiff_subset.trans sdiff_subset
  have small : Y.card ≤ U.card + Z.card + 3 := by
    have a : Y.card ≤ D.card+P.card := card_le_card_sdiff_add_card
    have b : D.card ≤ U.card+Z.card := card_le_card_sdiff_add_card
    omega
  have hi : (nbr c S (F ∩ B) x).card ≤ 3*m :=
    (row_palette fun i h => degree_bound H.sym (sub hx) (H.small i (mem_inter.mp h).2)).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans ff))
  have bound (v) (h : v ∈ Z) : X.card ≤ 16 * (nbr c S F v).card := by
    obtain ⟨a,b⟩ := mem_sel.mp h
    obtain ⟨g,d⟩ := mem_sdiff.mp a
    have su : sel X (Diff c x v) ⊆ (insert v P ∪ nbr c S (F ∩ B) x) ∪ nbr c S F v := by
      intro r hr
      obtain ⟨k,l⟩ := mem_sel.mp hr
      obtain ⟨rs,xr,i⟩ := mem_nbr.mp (part k)
      by_cases j : r ∈ insert v P
      · exact mem_union_left _ (mem_union_left _ j)
      simp only [mem_insert,not_or,← ne_eq] at j
      by_cases f : c x r ∈ F
      · exact mem_union_left _ (mem_union_right _ (mem_nbr.mpr ⟨rs,xr,mem_inter.mpr ⟨f,i⟩⟩))
      refine mem_union_right _ (mem_nbr.mpr ⟨rs,j.1.symm,?_⟩)
      exact by_contra fun q => (l.resolve_left j.1.symm) (agree v g d r k j.2 j.1.symm f q)
    have cost := (card_le_card su).trans ((card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add (card_insert_le ..) hi)) _))
    have p := H.pos
    unfold Near count at b
    omega
  have cost : Z.card*X.card ≤ 96*m^2 := by
    have zs : Z ⊆ S := fun _ h => sub (mem_sdiff.mp (mem_sel.mp h).1).1
    have t := below Z _ bound
    rw [← mul_sum] at t
    have lim := (total_rows Subset.rfl zs F).trans (mass_bound c S F A (fun i _ => H.all i))
    linarith only [t,lim,H.sq,Nat.mul_le_mul_right (2*A) ff]
  have cap : X.card ≤ m^2 := (card_le_card part).trans ((card_filter_le ..).trans (short.trans H.sq))
  have keep : 400*m^2 < U.card*X.card := by
    linarith only [prod,cost,cap,Nat.mul_le_mul_right X.card small,Nat.zero_le (m^2)]
  have many : 4 < U.card := by
    by_contra! bad
    exact not_le_of_gt keep (Nat.mul_le_mul (by omega) cap)
  exact ⟨U,us,keep,many,fun _ hv => by_contra fun e =>
    (mem_sdiff.mp hv).2 (mem_sel.mpr ⟨(mem_sdiff.mp hv).1,e⟩)⟩

lemma focus (H : Caps c S B m A) (live : θ ∉ B) (no : ¬Safe c θ) (short : S.card ≤ A)
    (part : ∀ x, R x ⊆ nbr c S B x) (sub : X ⊆ S)
    (large : ∀ x ∈ X, 10^6*m < (R x).card)
    (total : 100000*m^2 < ∑ x ∈ X, (R x).card) :
    ∃ x ∈ X, ∃ U ⊆ X, 400*m^2 < U.card*(R x).card ∧ 4 < U.card ∧
      ∀ v ∈ U, Near c (R x) x v := by
  obtain ⟨Y,yx,ys,sp⟩ := reserve_high part H short sub large total
  have ne : Y.Nonempty := by
    rcases Y.eq_empty_or_nonempty with e|e
    · rw [e,sum_empty] at ys;omega
    exact e
  obtain ⟨x,hx,top⟩ := exists_max_image Y (fun v => (R v).card) ne
  obtain ⟨U,u,h⟩ := near_rows H live no (yx.trans sub) sp hx (part x) (large _ (yx hx))
    (ys.trans_le (times Y _ top)) short
  exact ⟨x,yx hx,U,u.trans yx,h⟩

end Rainbow.Diamond
