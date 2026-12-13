import Rainbow.MatchHub
import Rainbow.Survive

/-! Matching forcing with three types of damage. Adapted from Rainbow.Survive. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {W E V C : Type*} [Fintype W] [Fintype E] {a b : E → W}
    {c : V → V → C} {K J : Finset W} {D : Finset E} {S P : Finset V} {F B : Finset C}
    {q h s m A : ℕ}

variable [DecidableEq V] [DecidableEq C] [Fintype C]

def SplitWood (a b : E → W) :=
  ∃ J : Finset W, Wood a b (internal a b J) ∧ Wood a b (internal a b Jᶜ)

/-- Only the vertices of S are used for the initial placements.
The outstanding paths may use the whole host, avoiding P. -/
theorem force_matching (H : Caps c S B m A) (dis : Disjoint S P)
    (ne : ∀ i, a i ≠ b i) (cut : MatchingCut a b K D)
    (split : SplitWood a b)
    (big : 2*Fintype.card W + 5*Fintype.card E + F.card + 4 ≤ h)
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card ≤ q)
    (cap : S.card ≤ A) (size : A*S.card ≤ m^3) (space : S.card^3 ≤ m^4)
    (hs : 1 ≤ s) (bound : A ≤ s*s) (fine : (s+1)^6 ≤ 8192*m^5)
    {u : ℕ} (eq : u = Fintype.card W + Fintype.card E)
    (large : cutoff q u h ≤ m) (few : multiplier q u h*(s+1) ≤ m)
    (price : (multiplier q u h*(s+1))^2*S.card ≤ m^3)
    (excess : clippedFactor q (K.card*width q+reserveSize h)*m^2 + 4*K.card*S.card + 2*(risk h*m^2) <
      mass c S B) : Done c a b P F := by
  subst u
  obtain ⟨U,sub,budget,clean⟩ := thin_centres c S h m H.pos space
  have n := card_le_card sub
  have paid : mass c S B ≤ mass c U B + 2*(risk h*m^2) :=
    (mass_drop H.sym B sub).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((times (S \ U) S.card (f := fun x => (nbr c S B x).card) (fun _ _ => card_le_card (filter_subset ..))).trans budget)) _)
  obtain ⟨O⟩ := off_rich c U q
  have fit : clippedFactor q (K.card*width q+reserveSize h)*m^2 + 4*K.card*U.card <
      mass c U B := by
    linarith only [excess,paid,Nat.mul_le_mul_left (4*K.card) n]
  rcases hub_or_full (H.sub sub Subset.rfl) O (fun _ z => distinct z rfl) (n.trans cap)
      ((Nat.mul_le_mul_left _ n).trans size) ((Nat.pow_le_pow_left n _).trans space)
      (by omega : 3 ≤ h) hs fine large few ((Nat.mul_le_mul_left _ n).trans price) fit with hub|full
  · exact matching_hub H dis ne cut (by omega : _ ≤ h) room sub clean hub
  obtain ⟨J,left,right⟩ := split
  exact full_done H.sym (fun i => ((H.sub sub Subset.rfl).all i).trans (Nat.mul_le_mul_left _ bound))
    (dis.mono_left sub) ne left right (by omega : _ ≤ h) room full

noncomputable def matchingToll (q h p j : ℕ) :=
  clippedFactor q (p*width q+reserveSize h) + 4*p + 2*j + 2 + 2*risk h

theorem resilient_matching (H : Caps c S B m A)
    (ne : ∀ i, a i ≠ b i) (cut : MatchingCut a b K D)
    (split : SplitWood a b)
    (big : 2*Fintype.card W + 5*Fintype.card E + F.card + 5 ≤ h)
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card + 1 ≤ q)
    (cap : S.card ≤ A) (size : A*S.card ≤ m^3) (space : S.card^3 ≤ m^4)
    (hs : 1 ≤ s) (bound : A ≤ s*s) (fine : (s+1)^6 ≤ 8192*m^5)
    {u : ℕ} (eq : u = Fintype.card W + Fintype.card E)
    (large : cutoff q u h ≤ m) (few : multiplier q u h*(s+1) ≤ m)
    (price : (multiplier q u h*(s+1))^2*S.card ≤ m^3)
    (excess : matchingToll q h K.card P.card*m^2 < mass c S B)
    {Z : V → V → Prop} (sym : ∀ x y, Z x y ↔ Z y x) (loss : volume S Z ≤ 2*A) :
    Surviving c a b Z P F := by
  let Y := S \ P
  have sub : Y ⊆ S := sdiff_subset
  have n := card_le_card sub
  have clean : Disjoint Y P := disjoint_left.mpr fun _ e => (mem_sdiff.mp e).2
  have M := masked_caps H sym loss
  have lf : (insert none (F.image (some : C → Option C))).card ≤ F.card+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  apply unmask_done
  apply force_matching (M.sub sub Subset.rfl) clean ne cut split (by omega : _ ≤ h)
    (by omega : _ ≤ q) (n.trans cap) ((Nat.mul_le_mul_left _ n).trans size)
    ((Nat.pow_le_pow_left n _).trans space) hs bound fine eq large few
    ((Nat.mul_le_mul_left _ n).trans price)
  have ml := masked_loss c Z S B
  have drop := remove_loss M S Subset.rfl P ∅
  simp only [sdiff_empty,card_empty,mul_zero,zero_mul,add_zero] at drop
  unfold matchingToll at excess
  unfold Y at *
  have sn := cap.trans H.sq
  linarith only [ml,loss,drop,excess,H.sq,Nat.mul_le_mul_left (4*K.card) (n.trans sn),
    Nat.mul_le_mul_left (2*P.card) sn]

end Rainbow.Routes
