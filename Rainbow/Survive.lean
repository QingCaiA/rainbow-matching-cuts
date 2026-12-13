import Rainbow.Combine
import Rainbow.Change

/-! Finite forcing with separate host, vertex and colour losses. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {W E V C : Type*} [Fintype W] [Fintype E] {a b : E → W}
    {c : V → V → C} {K J : Finset W} {D : Finset E} {S P : Finset V} {F B : Finset C}
    {q h s m A : ℕ}

variable [DecidableEq V] [DecidableEq C] [Fintype C]

/-- Only the vertices of S are used for the initial placements.
The outstanding paths may use the whole host, avoiding P. -/
theorem force_done (H : Caps c S B m A) (dis : Disjoint S P)
    (ne : ∀ i, a i ≠ b i) (cut : Almost a b K D)
    (split : ∃ J : Finset W, Wood a b (internal a b J) ∧ Wood a b (internal a b Jᶜ))
    (big : Fintype.card W + 5*Fintype.card E + F.card + 3 ≤ h)
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card ≤ q)
    (cap : S.card ≤ A) (size : A*S.card ≤ m^3) (space : S.card^3 ≤ m^4)
    (hs : 1 ≤ s) (bound : A ≤ s*s) (fine : (s+1)^6 ≤ 8192*m^5)
    {u : ℕ} (eq : u = Fintype.card W + Fintype.card E)
    (large : cutoff q u h ≤ m) (few : multiplier q u h*(s+1) ≤ m)
    (price : (multiplier q u h*(s+1))^2*S.card ≤ m^3)
    (excess : clippedFactor q (K.card*width q+spokeCost h)*m^2 + 4*K.card*S.card <
      mass c S B) : Done c a b P F := by
  subst u
  obtain ⟨O⟩ := off_rich c S q
  rcases hub_or_full H O (fun _ z => distinct z rfl) cap size space (by omega : 3 ≤ h)
      hs fine large few price excess with hub|full
  · exact hub_done H dis ne cut (by omega : _ ≤ h) room hub
  obtain ⟨J,left,right⟩ := split
  exact full_done H.sym (fun i => (H.all i).trans (Nat.mul_le_mul_left _ bound))
    dis ne left right big room full

def Surviving (c : V → V → C) (a b : E → W) (Z : V → V → Prop)
    (P : Finset V) (F : Finset C) :=
  ∃ (f : W → V) (g : E → V), Function.Injective f ∧ Placed c a b f g univ ∧
    (∀ x, f x ∉ P) ∧ Clear c a b f g (fun _ => P) (fun _ => F) univ ∧
    ∀ i x, End a b i x → ¬ Z (f x) (g i)

omit [Fintype W] [DecidableEq V] [Fintype C] in
theorem unmask_done {Z : V → V → Prop}
    (hit : Done (masked c Z) a b P (insert none (F.image some))) :
    Surviving c a b Z P F := by
  obtain ⟨f,g,inj,old,safe,free⟩ := hit
  have live (i : E) (x : W) (e : End a b i x) : ¬ Z (f x) (g i) := by
    intro h
    exact (free i (mem_univ _)).2 x e (by simp [masked,h])
  refine ⟨f,g,inj,⟨old.fresh,old.inj,?_⟩,safe,?_,live⟩
  · intro i hi j hj x y u v eq
    apply old.unique i hi j hj x y u v
    simp only [masked,if_neg (live i x u),if_neg (live j y v),eq]
  intro i hi
  refine ⟨(free i hi).1,fun x e h' => (free i hi).2 x e ?_⟩
  rw [masked,if_neg (live i x e)]
  exact mem_insert_of_mem (mem_image_of_mem _ h')

noncomputable def toll (q h p j : ℕ) :=
  clippedFactor q (p*width q+spokeCost h) + 4*p + 2*j + 2

theorem resilient_forest (H : Caps c S B m A)
    (ne : ∀ i, a i ≠ b i) (cut : Almost a b K D)
    (split : ∃ J : Finset W, Wood a b (internal a b J) ∧ Wood a b (internal a b Jᶜ))
    (big : Fintype.card W + 5*Fintype.card E + F.card + 4 ≤ h)
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card + 1 ≤ q)
    (cap : S.card ≤ A) (size : A*S.card ≤ m^3) (space : S.card^3 ≤ m^4)
    (hs : 1 ≤ s) (bound : A ≤ s*s) (fine : (s+1)^6 ≤ 8192*m^5)
    {u : ℕ} (eq : u = Fintype.card W + Fintype.card E)
    (large : cutoff q u h ≤ m) (few : multiplier q u h*(s+1) ≤ m)
    (price : (multiplier q u h*(s+1))^2*S.card ≤ m^3)
    (excess : toll q h K.card P.card*m^2 < mass c S B)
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
  apply force_done (M.sub sub Subset.rfl) clean ne cut split (by omega : _ ≤ h)
    (by omega : _ ≤ q) (n.trans cap) ((Nat.mul_le_mul_left _ n).trans size)
    ((Nat.pow_le_pow_left n _).trans space) hs bound fine eq large few
    ((Nat.mul_le_mul_left _ n).trans price)
  have ml := masked_loss c Z S B
  have drop := remove_loss M S Subset.rfl P ∅
  simp only [sdiff_empty,card_empty,mul_zero,zero_mul,add_zero] at drop
  unfold toll at excess
  unfold Y at *
  have sn := cap.trans H.sq
  linarith only [ml,loss,drop,excess,H.sq,Nat.mul_le_mul_left (4*K.card) (n.trans sn),
    Nat.mul_le_mul_left (2*P.card) sn]

end Rainbow.Routes
