import Rainbow.Agreement

/-! High degree at either scale forces genuine twins.  The bound
depends on the sum of the degrees, not the number of high rows. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {c : V → V → C} {S X Y U : Finset V} {B : Finset C} {m A : ℕ}
  {x y w v s t r : V}

def Reserve (c : V → V → C) (S : Finset V) (B : Finset C) (m : ℕ) (Y : Finset V) :=
  ∀ w r : V, ∃ s ∈ S, s ∉ Y ∧ s ≠ w ∧ s ≠ r ∧ 10^6*m < (nbr c S B s).card ∧
    ∀ x ∈ Y, Sees c S B m s x

lemma reserve_high (H : Caps c S B m A) (short : S.card ≤ A) (sub : X ⊆ S)
    (large : ∀ x ∈ X, 10^6*m < (nbr c S B x).card)
    (total : 100000*m^2 < ∑ x ∈ X, (nbr c S B x).card) :
    ∃ Y ⊆ X, 1000*m^2 < (∑ x ∈ Y, (nbr c S B x).card) ∧ Reserve c S B m Y := by
  obtain ⟨s,hs,D,dx,sd,ld,vs⟩ := heavy_row (q := 20000) H short sub (by omega)
  obtain ⟨t,ht,G,gd,tg,lg,vt⟩ := heavy_row (q := 5000) H short (dx.trans sub) (by omega)
  obtain ⟨u,hu,Y,yg,uy,ly,vu⟩ := heavy_row (q := 1000) H short (gd.trans (dx.trans sub)) (by omega)
  have st : s ≠ t := fun e => sd (e.symm ▸ ht)
  have su : s ≠ u := fun e => sd (e.symm ▸ gd hu)
  have tu : t ≠ u := fun e => tg (e.symm ▸ hu)
  refine ⟨Y,yg.trans (gd.trans dx),ly,?_⟩
  intro w r
  by_cases a : s ≠ w ∧ s ≠ r
  · exact ⟨s,sub hs,fun e => sd (gd (yg e)),a.1,a.2,large _ hs,fun x hx => vs x (gd (yg hx))⟩
  by_cases b : t ≠ w ∧ t ≠ r
  · exact ⟨t,sub (dx ht),fun e => tg (yg e),b.1,b.2,large _ (dx ht),fun x hx => vt x (yg hx)⟩
  have d : u ≠ w ∧ u ≠ r := by
    by_cases sw : s = w
    · have tr : t = r := by_contra fun h => b ⟨fun e => st (sw.trans e.symm),h⟩
      exact ⟨fun e => su (sw.trans e.symm),fun e => tu (tr.trans e.symm)⟩
    have sr : s = r := by_contra fun h => a ⟨sw,h⟩
    have tw : t = w := by_contra fun h => b ⟨h,fun e => st (sr.trans e.symm)⟩
    exact ⟨fun e => tu (tw.trans e.symm),fun e => su (sr.trans e.symm)⟩
  exact ⟨u,sub (dx (gd hu)),uy,d.1,d.2,large _ (dx (gd hu)),vu⟩

lemma block (H : Caps c S B m A) (no : ¬Graph.Copy c univ Target)
    (sp : Reserve c S B m Y) (hx : x ∈ Y) (hy : y ∈ Y) (hv : v ∈ Y)
    (l : Link c x y w) (vx : v ≠ x) (vy : v ≠ y) (vw : v ≠ w)
    (jr : x ≠ r) (yr : y ≠ r) (wr : w ≠ r) (vr : v ≠ r)
    (a : c x r ∉ ({c x w,c y w} : Finset C)) (b : c v r ∉ ({c x w,c y w} : Finset C)) :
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
  have cls : [c x w,c y w,c x r,c v r].Nodup := by
    simp only [mem_insert,mem_singleton,not_or,← ne_eq] at a b
    simp [l.2.2,a.1.symm,a.2.symm,b.1.symm,b.2.symm,diff]
  exact no (three_join H hs pts cls (fun _ h => (mem_sel.mp h).1) size (fun _ h => (mem_sel.mp h).2))

lemma mismatch (H : Caps c S B m A) (no : ¬Graph.Copy c univ Target)
    (sp : Reserve c S B m Y) (hx : x ∈ Y) (hy : y ∈ Y) (hv : v ∈ Y)
    (l : Link c x y w) (vx : v ≠ x) (vy : v ≠ y) (vw : v ≠ w)
    (xs : x ∈ S) :
    count (nbr c S B x) (Diff c x v) ≤
      3+2*m+(nbr c S {c x w,c y w} v).card := by
  let Z := nbr c S B x
  let F := ({c x w,c y w} : Finset C)
  have fi : F.card ≤ 2 := (card_insert_le ..).trans (by simp)
  have hi : (nbr c S (F ∩ B) x).card ≤ 2*m :=
    (row_palette fun i h => degree_bound H.sym xs (H.small i (mem_inter.mp h).2)).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans fi))
  have lim : ({y,w,v} : Finset V).card ≤ 3 := (card_insert_le ..).trans
    (Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) _)
  have su : sel Z (Diff c x v) ⊆ ({y,w,v} ∪ nbr c S (F ∩ B) x) ∪ nbr c S F v := by
    intro r hr
    obtain ⟨g,k⟩ := mem_sel.mp hr
    obtain ⟨rs,xr,i⟩ := mem_nbr.mp g
    by_cases a : r ∈ ({y,w,v} : Finset V)
    · exact mem_union_left _ (mem_union_left _ a)
    simp only [mem_insert,mem_singleton,not_or,← ne_eq] at a
    by_cases f : c x r ∈ F
    · exact mem_union_left _ (mem_union_right _ (mem_nbr.mpr ⟨rs,xr,mem_inter.mpr ⟨f,i⟩⟩))
    apply mem_union_right
    refine mem_nbr.mpr ⟨rs,a.2.2.symm,?_⟩
    by_contra b
    exact (k.resolve_left a.2.2.symm)
      (block H no sp hx hy hv l vx vy vw xr a.1.symm a.2.1.symm a.2.2.symm f b)
  exact (card_le_card su).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add lim hi)) _))

set_option maxHeartbeats 1500000 in
lemma concentrate (H : Caps c S B m A) (no : ¬Graph.Copy c univ Target) (short : S.card ≤ A)
    (sub : Y ⊆ S) (sp : Reserve c S B m Y) (hx : x ∈ Y)
    (large : 10^6*m < (nbr c S B x).card)
    (prod : 1000*m^2 < Y.card*(nbr c S B x).card) :
    5*m^2 < (clan c S x).card*(nbr c S B x).card := by
  by_cases all : Y ⊆ clan c S x
  · exact lt_of_lt_of_le (by omega : 5*m^2 < Y.card*(nbr c S B x).card)
      (Nat.mul_le_mul_right _ (card_le_card all))
  obtain ⟨y,hy,out⟩ := not_subset.mp all
  obtain ⟨w,l⟩ := not_same (show ¬Same c x y from fun t => out (mem_sel.mpr ⟨sub hy,t⟩))
  let W := nbr c S B x
  let F := ({c x w,c y w} : Finset C)
  let D := Y \ ({x,y,w} : Finset V)
  let Z := sel D fun v => ¬Near c W x v
  let U := D \ Z
  have us : U ⊆ S := sdiff_subset.trans (sdiff_subset.trans sub)
  have small : Y.card ≤ U.card + Z.card + 3 := by
    have a : Y.card ≤ D.card+({x,y,w} : Finset V).card := card_le_card_sdiff_add_card
    have b : D.card ≤ U.card+Z.card := card_le_card_sdiff_add_card
    have p : ({x,y,w} : Finset V).card ≤ 3 := (card_insert_le ..).trans
      (Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) _)
    omega
  have bound (v) (h : v ∈ Z) : W.card ≤ 16 * (nbr c S F v).card := by
    obtain ⟨a,b⟩ := mem_sel.mp h
    obtain ⟨g,d⟩ := mem_sdiff.mp a
    simp only [mem_insert,mem_singleton,not_or,← ne_eq] at d
    have cost := mismatch H no sp hx hy g l d.1 d.2.1 d.2.2 (sub hx)
    have p := H.pos
    unfold Near at b
    unfold W F at *
    omega
  have cost : Z.card*W.card ≤ 64*m^2 := by
    have zs : Z ⊆ S := fun _ h => sub (mem_sdiff.mp (mem_sel.mp h).1).1
    have t := below Z _ bound
    rw [← mul_sum] at t
    have lim := (total_rows Subset.rfl zs F).trans (mass_bound c S F A (fun i _ => H.all i))
    have a : F.card ≤ 2 := (card_insert_le ..).trans (by simp)
    linarith only [t,lim,H.sq,Nat.mul_le_mul_right (2*A) a]
  have cap : W.card ≤ m^2 := (card_filter_le ..).trans (short.trans H.sq)
  have keep : 5*m^2 < U.card*W.card := by
    change 1000*m^2 < Y.card*W.card at prod
    linarith only [prod,cost,cap,Nat.mul_le_mul_right W.card small,Nat.zero_le (m^2)]
  have many : 4 < U.card := by
    by_contra! bad
    exact not_le_of_gt keep (Nat.mul_le_mul (by omega) cap)
  have ok (v) (hv : v ∈ U) : Near c W x v := by
    by_contra e
    exact (mem_sdiff.mp hv).2 (mem_sel.mpr ⟨(mem_sdiff.mp hv).1,e⟩)
  exact keep.trans_le (Nat.mul_le_mul_right _ (card_le_card
    (force_equal H no (sub hx) Subset.rfl large us many ok)))

lemma high_clan (H : Caps c S B m A) (no : ¬Graph.Copy c univ Target) (short : S.card ≤ A)
    (sub : X ⊆ S) (large : ∀ x ∈ X, 10^6*m < (nbr c S B x).card)
    (total : 100000*m^2 < ∑ x ∈ X, (nbr c S B x).card) :
    ∃ x ∈ X, 5*m^2 < (clan c S x).card*(nbr c S B x).card := by
  obtain ⟨Y,yx,ys,sp⟩ := reserve_high H short sub large total
  have ne : Y.Nonempty := by
    rcases Y.eq_empty_or_nonempty with e|e
    · rw [e,sum_empty] at ys;omega
    exact e
  obtain ⟨x,hx,top⟩ := exists_max_image Y (fun v => (nbr c S B v).card) ne
  exact ⟨x,yx hx,concentrate H no short (yx.trans sub) sp hx (large _ (yx hx))
    (ys.trans_le (times Y _ top))⟩

lemma cluster (H : Caps c S B m A) (no : ¬Graph.Copy c univ Target)
    (cap : S.card ≤ A) (size : A*S.card ≤ m^3) (space : S.card^3 ≤ m^4)
    (many : (mediumCost+1000000)*m^2 < mass c S B) :
    ∃ z ∈ S, 10^12*m < (nbr c S B z).card ∧
      5*m^2 < (clan c S z).card*(nbr c S B z).card := by
  let R := sel S fun x => (nbr c S B x).card ≤ 10^12*m
  have rs : R ⊆ S := fun _ e => (mem_sel.mp e).1
  have le := card_le_card rs
  have low : mass c R B < mediumCost*m^2 := by
    by_contra! fail
    exact no (medium (H.sub rs Subset.rfl) (le.trans cap) ((Nat.mul_le_mul_left A le).trans size)
      ((Nat.pow_le_pow_left le 3).trans space) (fun _ h =>
        (card_le_card (filter_subset_filter _ rs)).trans (mem_sel.mp h).2) fail)
  let X := S \ R
  have total : 100000*m^2 < ∑ x ∈ X, (nbr c S B x).card := by
    have t := mass_drop H.sym B rs
    unfold X
    linarith only [t,low,many,Nat.zero_le (m^2)]
  have high (x) (hx : x ∈ X) : 10^12*m < (nbr c S B x).card :=
    lt_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_sel.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  obtain ⟨z,hz,h⟩ := high_clan H no cap sdiff_subset (fun x hx => by have := high x hx;omega) total
  exact ⟨z,(mem_sdiff.mp hz).1,high z hz,h⟩

end Rainbow.Diamond
