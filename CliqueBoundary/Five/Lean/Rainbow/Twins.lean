import Rainbow.ForkJoin
import Rainbow.Medium
import Rainbow.Weighted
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

variable {x y w s v : V}
def Same (c : V → V → C) (x y : V) : Prop :=
  ∀ w, x ≠ w → y ≠ w → c x w = c y w

lemma Same.refl (x : V) : Same c x x := fun _ _ _ => rfl
lemma Same.rev (h : Same c x y) : Same c y x := fun _ g k => (h _ k g).symm
lemma Same.comp (h : Same c x y) (g : Same c y z) (sym : ∀ x y, c x y = c y x) :
    Same c x z := by
  by_cases e : x = z
  · subst z; exact Same.refl _
  intro w a b
  by_cases k : y = w
  · subst w
    exact (sym _ _).trans ((g _ a.symm (Ne.symm e)).trans
      ((sym _ _).trans ((h _ e b.symm).trans (sym _ _))))
  exact (h w a k).trans (g w k b)

lemma not_same (h : ¬Same c x y) : ∃ w, Link c x y w := by
  unfold Same at h
  push_neg at h
  exact h

noncomputable def clan (c : V → V → C) (S : Finset V) (z : V) :=
  sel S (Same c z)

lemma class_degree (sym : ∀ x y, c x y = c y x)
    (h : x ∈ clan c S z) (_hs : y ∈ S) (ne : x ≠ y) :
    (clan c S z).card ≤ (nbr c S {c x y} y).card+1 := by
  apply le_trans _ (card_insert_le y _)
  apply card_le_card
  intro v hv
  by_cases e : v = y
  · exact mem_insert.mpr (.inl e)
  have r := (mem_sel.mp hv).2.rev.comp (mem_sel.mp h).2 sym
  exact mem_insert_of_mem (mem_nbr.mpr
    ⟨(mem_sel.mp hv).1,Ne.symm e,mem_singleton.mpr ((sym _ _).trans (r y e ne))⟩)

lemma class_cap (H : Caps c S B m A) (hz : z ∈ S) :
    (clan c S z).card ≤ 2*(Nat.sqrt A+1) := by
  let Z := clan c S z
  have t : z ∈ Z := mem_sel.mpr ⟨hz,Same.refl _⟩
  have st : Z ⊆ S := fun _ h => (mem_sel.mp h).1
  by_contra! small
  change _ < Z.card at small
  obtain ⟨w,nw,ww⟩ := exists_mem_ne (show 1 < Z.card by omega) z
  let U := Z.erase z
  have per (v) (hv : v ∈ U) : Z.card-1 ≤ (nbr c S {c z w} v).card := by
    obtain ⟨e,k⟩ := mem_erase.mp hv
    have eq : c z v = c z w := (H.sym _ _).trans
      ((((mem_sel.mp k).2.rev.comp (mem_sel.mp nw).2 H.sym) _ e ww).trans (H.sym _ _))
    have le := class_degree H.sym t (st k) e.symm
    rw [eq] at le
    exact Nat.sub_le_iff_le_add.mpr le
  have b := (below U _ per).trans ((total_rows Subset.rfl (erase_subset _ _ |>.trans st)
    _).trans (H.all (c z w)))
  unfold U at b
  rw [card_erase_of_mem t] at b
  have l : 2*(Nat.sqrt A+1) ≤ Z.card-1 := by omega
  linarith only [b,Nat.mul_le_mul l l,Nat.lt_succ_sqrt A,Nat.zero_le A]

def Sees (c : V → V → C) (S : Finset V) (B : Finset C) (m : ℕ) (s x : V) : Prop :=
  count (nbr c S B s) (fun u => ¬Rich c 40 x u) ≤ 4100*m

lemma heavy_row (H : Caps c S B m A) (capS : S.card ≤ A) (sub : X ⊆ S)
    (massive : 2*((q+1)*m^2) < ∑ x ∈ X, (nbr c S B x).card) :
    ∃ s ∈ X, ∃ Y ⊆ X, s ∉ Y ∧ q*m^2 < (∑ x ∈ Y, (nbr c S B x).card) ∧
      ∀ x ∈ Y, Sees c S B m s x := by
  let r (x) := (nbr c S B x).card
  obtain ⟨s,hs,h⟩ : ∃ s ∈ X, (q+1)*m^2 < ∑ x ∈ sel X (Sees c S B m s), r x := by
    by_contra! no
    exact not_le_of_gt massive (weighted_cover X r (Sees c S B m)
      (fun _ hx _ hy => dichotomy H (sub hx) (sub hy)) no)
  let T := sel X (Sees c S B m s)
  have st : T ⊆ X := fun _ u => (mem_sel.mp u).1
  refine ⟨s,hs,T.erase s,(erase_subset ..).trans st,not_mem_erase _ _,?_,
    fun _ h => (mem_sel.mp (mem_erase.mp h).2).2⟩
  have ss : s ∈ T := mem_sel.mpr ⟨hs,or_self_iff.mp (dichotomy H (sub hs) (sub hs))⟩
  have cap : r s ≤ m^2 := (card_filter_le _ _).trans (capS.trans H.sq)
  rw [← add_sum_erase T r ss] at h
  unfold r at h cap
  linarith only [h,cap]

lemma cluster (H : Caps c S B m A) (no : ¬Graph.Copy c univ Target)
    (cap : S.card ≤ A) (size : A*S.card ≤ m^3) (space : S.card^3 ≤ m^4)
    (many : (mediumCost+100)*m^2 < mass c S B) :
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
  let r (x) := (nbr c S B x).card
  have total : 2*((20+1)*m^2) < ∑ x ∈ X, r x := by
    have t := mass_drop H.sym B rs
    unfold X r
    linarith only [t,low,many,Nat.zero_le (m^2)]
  have high (x) (hx : x ∈ X) : 10^12*m < r x :=
    lt_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_sel.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have sub : X ⊆ S := sdiff_subset
  obtain ⟨s,hs,Y,ys,nsy,sy,vis⟩ := heavy_row H cap sub total
  have more : 2*((5+1)*m^2) < ∑ x ∈ Y, r x := by
    unfold r
    linarith only [sy,Nat.zero_le (m^2)]
  obtain ⟨t,ht,Z,zy,ntz,sz,vit⟩ := heavy_row H cap (ys.trans sub) more
  have st : s ≠ t := fun h => nsy (h.symm ▸ ht)
  have ne : Z.Nonempty := by
    rcases Z.eq_empty_or_nonempty with e|e
    · rw [e,sum_empty] at sz; omega
    exact e
  obtain ⟨z,hz,top⟩ := exists_max_image Z r ne
  have zx := zy.trans ys
  have all : Z ⊆ clan c S z := by
    intro v hv
    refine mem_sel.mpr ⟨sub (zx hv),?_⟩
    apply Classical.byContradiction
    intro h
    obtain ⟨w,path⟩ := not_same h
    have maxd (a) (ha : a ∈ X) : 10^7*m < r a :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 10^7 ≤ 10^12)) (high a ha)
    by_cases e : s = w
    · exact no (junction H (sub (ys ht)) path (fun e => ntz (e.symm ▸ hz))
        (fun e => ntz (e.symm ▸ hv)) (fun g => st (e.trans g.symm)) Subset.rfl
        (maxd _ (ys ht)) (vit _ hz) (vit _ hv))
    exact no (junction H (sub hs) path (fun a => nsy (a.symm ▸ zy hz))
      (fun a => nsy (a.symm ▸ zy hv)) e Subset.rfl (maxd _ hs) (vis _ (zy hz)) (vis _ (zy hv)))
  exact ⟨z,sub (zx hz),high z (zx hz),sz.trans_le ((times Z (r z) top).trans
    (Nat.mul_le_mul_right _ (card_le_card all)))⟩

end Rainbow.Pent
