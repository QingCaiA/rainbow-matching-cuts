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
    {c : V → V → C} {θ : C} {T U : Finset (V × V)} {z : V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}

variable {x y w s v : V}
/-- No usable two-edge link. This relation need not be transitive. -/
def Mute (c : V → V → C) (θ : C) (x y : V) : Prop :=
  ∀ w, x ≠ w → y ≠ w → c x w ≠ θ → c y w ≠ θ → c x w = c y w

lemma Mute.rev (h : Mute c θ x y) : Mute c θ y x :=
  fun _ g k a b => (h _ k g b a).symm

lemma speak (h : ¬Mute c θ x y) : ∃ w, Link c x y w ∧ c x w ≠ θ ∧ c y w ≠ θ := by
  unfold Mute at h
  push_neg at h
  obtain ⟨u,l,g,i,j,k⟩ := h
  exact ⟨u,⟨l,g,k⟩,i,j⟩

variable {R : V → Finset V}

def Sees (c : V → V → C) (S : Finset V) (B : Finset C) (m : ℕ) (s x : V) : Prop :=
  count (nbr c S B s) (fun u => ¬Rich c 50 x u) ≤ 5100*m

lemma heavy_row (part : ∀ x, R x ⊆ nbr c S B x) (H : Caps c S B m A) (capS : S.card ≤ A) (sub : X ⊆ S)
    (massive : 2*((q+1)*m^2) < ∑ x ∈ X, (R x).card) :
    ∃ s ∈ X, ∃ Y ⊆ X, s ∉ Y ∧ q*m^2 < (∑ x ∈ Y, (R x).card) ∧
      ∀ x ∈ Y, Sees c S B m s x := by
  let r (x) := (R x).card
  obtain ⟨s,hs,h⟩ : ∃ s ∈ X, (q+1)*m^2 < ∑ x ∈ sel X (Sees c S B m s), r x := by
    by_contra! no
    exact not_le_of_gt massive (weighted_cover X r (Sees c S B m)
      (fun _ hx _ hy => dichotomy H (sub hx) (sub hy)) no)
  let T := sel X (Sees c S B m s)
  have st : T ⊆ X := fun _ u => (mem_sel.mp u).1
  refine ⟨s,hs,T.erase s,(erase_subset ..).trans st,not_mem_erase _ _,?_,
    fun _ h => (mem_sel.mp (mem_erase.mp h).2).2⟩
  have ss : s ∈ T := mem_sel.mpr ⟨hs,or_self_iff.mp (dichotomy H (sub hs) (sub hs))⟩
  have cap : r s ≤ m^2 := (card_le_card (part s)).trans ((card_filter_le ..).trans (capS.trans H.sq))
  rw [← add_sum_erase T r ss] at h
  unfold r at h cap
  linarith only [h,cap]

end Rainbow.Diamond


