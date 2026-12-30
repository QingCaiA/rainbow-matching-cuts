import Rainbow.GrowTwo
import Rainbow.MatchForce
/-! A dichotomy after clipping. The independent set is placed on rich
rows. It never needs an auxiliary split into induced forests. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes.Port
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {m A k d q h : ℕ}
    {T U : Finset (V × V)}

variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}
  {I P : Finset V} {K X : Finset W} {D J : Finset E} {F : Finset C}
  {f : W → V} {g : E → V}
variable [Fintype C]

theorem clique_done (dis : Disjoint S P) (ne : ∀ i, a i ≠ b i)
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card ≤ q)
    (cl : Clique c S q (Fintype.card W + 1)) : Done c a b P F := by
  obtain ⟨Y,sub,big,rich⟩ := cl
  obtain ⟨v,_⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := W) (β := ↥Y) (by simp [big])
  let r (x : W) := (e x).val
  have inj : Function.Injective r := fun _ _ h => e.injective (Subtype.ext h)
  have empty : Placed c a b r (fun _ => v) ∅ := by constructor <;> simp
  obtain ⟨g,placed,clear,_⟩ := extend_paths (P := fun _ => P) (L := fun _ => F)
    empty (by simp [Clear]) (fun i _ => rich _ (e _).property _ (e _).property
      (fun eq => ne i (inj eq))) (by intros; dsimp; omega) univ (empty_subset _)
  exact ⟨r,g,inj,placed,fun x => disjoint_left.mp dis (sub (e x).property),clear⟩

theorem pool_done (H : Field c S B m A k) (dis : Disjoint S P)
    (ne : ∀ i, a i ≠ b i) (cut : MatchingCut a b K D)
    (big : 2*Fintype.card W + 5*Fintype.card E + F.card + 4 ≤ h)
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card ≤ q)
    (ci : I.card = K.card) (R : Pool c S B m k q (need h) d T I) : Done c a b P F := by
  have ic := ci.le.trans (card_le_univ _)
  obtain ⟨r,g,loc,pre⟩ := plant H R ne cut (F := F) (by omega) univ 0 (by rw [card_univ]; omega)
  have eq : part a b (internal a b Kᶜ) univ = internal a b Kᶜ := by
    ext i
    simp [part,mem_internal]
  rw [eq] at pre
  have ok : Placed c a b r g (internal a b Kᶜ) :=
    ⟨fun i hi x => pre.out i hi x (mem_univ _),pre.mono,pre.uniq⟩
  have inside (x) : ∃ t ∈ T, r x = Prod.fst t := by
    obtain ⟨t,ht,e⟩ := mem_image.mp (loc x (mem_univ _))
    exact ⟨t,back ht,e.symm⟩
  have inj : Function.Injective r := fun _ _ v => pre.inj (mem_univ _) (mem_univ _) v
  obtain ⟨t,_⟩ := depth H R (by omega) le_rfl
  let z := t.1
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥K) (β := ↥I) (by simp [ci])
  let l (x : W) := if hx : x ∈ K then (e ⟨x,hx⟩).val else z
  have read (x : W) (hx : x ∈ K) : l x = (e ⟨x,hx⟩).val := dif_pos hx
  have mono : Set.InjOn l ↑K := by
    intro x hx y hy eq'
    rw [read x hx,read y hy] at eq'
    exact congrArg Subtype.val (e.injective (Subtype.ext eq'))
  have la (x : W) (hx : x ∈ K) : l x ∈ I := by rw [read x hx]; exact (e _).property
  have empty : internal a b K = ∅ := eq_empty_of_forall_not_mem
    fun i hi => cut.indep i (mem_internal.mp hi).1 (mem_internal.mp hi).2
  have lp : Placed c a b l (fun _ => z) (internal a b K) := by
    rw [empty]; constructor <;> simp
  have cross (x) (hx : x ∈ I) (y) : Rich c q x (r y) := by
    obtain ⟨s,hs,eq'⟩ := inside y
    rw [eq']; exact R.cross x hx _ hs
  have ra (x) (_ : x ∈ Kᶜ) : r x ∈ S \ I := by
    obtain ⟨s,hs,eq'⟩ := inside x
    exact mem_sdiff.mpr ⟨eq'.symm ▸ (rec_mem R.sub hs).1,fun u => distinct (cross _ u x) rfl⟩
  exact join_sides mono inj.injOn la ra lp ok (by simp [empty]) pre.mid
    (by simp [empty]) (by simpa [inks,empty] using pre.clear)
    (disjoint_left.mpr fun _ hx v => (mem_sdiff.mp v).2 hx)
    (dis.mono_left R.rows) (dis.mono_left sdiff_subset)
    (fun x hx y _ => cross _ (la x hx) y) room

noncomputable def quota (q h p w : ℕ) :=
  limit (p*width q+reserveSize h) q p (need h) (w+1) + 4*p + 2*risk h

theorem force (H : Caps c S B m A) (dis : Disjoint S P)
    (ne : ∀ i, a i ≠ b i) (cut : MatchingCut a b K D)
    (big : 2*Fintype.card W + 5*Fintype.card E + F.card + 4 ≤ h)
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card ≤ q)
    (cap : S.card ≤ A) (size : A*S.card ≤ m^3) (space : S.card^3 ≤ m^4)
    (excess : quota q h K.card (Fintype.card W)*m^2 < mass c S B) : Done c a b P F := by
  obtain ⟨U,sub,budget',clean⟩ := thin_centres c S h m H.pos space
  have n := card_le_card sub
  have paid : mass c S B ≤ mass c U B + 2*(risk h*m^2) :=
    (mass_drop H.sym B sub).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((times (S \ U) S.card (f := fun x => (nbr c S B x).card)
        (fun _ _ => card_le_card (filter_subset ..))).trans budget')) _)
  obtain ⟨O⟩ := off_rich c U q
  let k := K.card*width q+reserveSize h
  let X := sel U (fun x => k*m < (nbr c U B x).card)
  by_cases many : 2*K.card < X.card
  · exact matching_hub H dis ne cut big room sub clean
      (hub_of_many (H.sub sub Subset.rfl) O many)
  let Y := U \ X
  have yu : Y ⊆ U := sdiff_subset
  have ys := yu.trans sub
  have bound : (U \ Y).card ≤ 2*K.card := by
    apply le_trans _ (le_of_not_gt many)
    exact card_le_card fun _ e => by
      obtain ⟨x,y⟩ := mem_sdiff.mp e
      exact by_contra fun z => y (mem_sdiff.mpr ⟨x,z⟩)
  have clip (x : V) (hx : x ∈ Y) : (nbr c Y B x).card ≤ k*m :=
    (card_le_card (filter_subset_filter _ yu)).trans
      (le_of_not_gt fun z => (mem_sdiff.mp hx).2 (mem_sel.mpr ⟨yu hx,z⟩))
  have drop : mass c U B ≤ mass c Y B + 2*(2*K.card*U.card) :=
    (mass_drop H.sym B yu).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((times _ _ (fun _ _ => card_le_card (filter_subset ..))).trans
        (Nat.mul_le_mul_right U.card bound))) _)
  have field : Field c Y B m A k :=
    ⟨H.sub ys Subset.rfl,by unfold k reserveSize; omega,clip,(card_le_card ys).trans cap,
      (Nat.mul_le_mul_left _ (card_le_card ys)).trans size,
      (Nat.pow_le_pow_left (card_le_card ys) _).trans space⟩
  have cost : limit k q K.card (need h) (Fintype.card W+1)*m^2 ≤ mass c Y B := by
    unfold quota at excess
    unfold k
    linarith only [drop,paid,excess,Nat.mul_le_mul_left K.card (n.trans (cap.trans H.sq))]
  rcases obtain_pool field (by unfold need; omega) cost with cl|⟨d,T,I,ci,R⟩
  · exact clique_done (dis.mono_left ys) ne room cl
  exact pool_done field (dis.mono_left ys) ne cut big room ci R

end Rainbow.Routes.Port
