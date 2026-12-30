import Rainbow.ForkJoin
import Rainbow.Medium
import Rainbow.Weighted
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
  count (nbr c S B s) (fun u => ¬Rich c 50 x u) ≤ 5100*m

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

end Rainbow.Diamond
