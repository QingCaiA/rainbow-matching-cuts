import Rainbow.ColumnRoute
import Rainbow.RecordCaps

/-! Bounded small degree. No hypothesis about a cut of the target is used.
The extraction on the first coordinate is adapted from Port.sparse_aux. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Pent
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
   {c : V → V → C} {T U : Finset (V × V)} {z : V} {S : Finset V}
   {B : Finset C} {m q k d A : ℕ}

lemma sparse_first {w L D : ℕ} (lp : 1 ≤ L)
    (sz : L^w*(L*D) ≤ T.card) :
    Clique c (T.image Prod.fst) q w ∨ ∃ d ≥ D, ∃ U ⊆ T, U.card = L*d ∧
      ∀ r ∈ U, reach c q U Prod.fst r.1 ≤ d := by
  induction w generalizing T with
  | zero => exact .inl ⟨∅,empty_subset _,by simp,by simp⟩
  | succ w ih =>
    let d := L^w*(L*D)
    rw [pow_succ',mul_assoc] at sz
    obtain ⟨Y,sy,cy⟩ := exists_subset_card_eq sz
    by_cases stop : ∀ r ∈ Y, reach c q Y Prod.fst r.1 ≤ d
    · have ge : D ≤ d := (Nat.le_mul_of_pos_left _ lp).trans
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos lp))
      exact .inr ⟨d,ge,Y,sy,cy,stop⟩
    push_neg at stop
    obtain ⟨r,hr,hi⟩ := stop
    let X := sel Y fun z => Rich c q r.1 z.1
    have xt : X ⊆ T := fun _ h => sy (mem_sel.mp h).1
    rcases ih (T := X) hi.le with ⟨I,sI,ci,g⟩|⟨e,de,U,ux,h⟩
    · have link (x) (hx : x ∈ I) : Rich c q r.1 x := by
        obtain ⟨z,hz,rfl⟩ := mem_image.mp (sI hx)
        exact (mem_sel.mp hz).2
      have no : r.1 ∉ I := fun h => distinct (link _ h) rfl
      refine .inl ⟨insert r.1 I,insert_subset (mem_image_of_mem _ (sy hr))
        (sI.trans (image_mono _ xt)),by rw [card_insert_of_not_mem no,ci],?_⟩
      intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
      · contradiction
      · exact link y hy
      · exact flip (link x hx)
      exact g x hx y hy ne
    exact .inr ⟨e,de,U,ux.trans xt,h⟩


lemma all_rich (sym : ∀ x y, c x y = c y x) (cl : Port.Clique c S 40 5) :
    Graph.Copy c univ Target := by
  obtain ⟨Y,_,cy,rich⟩ := cl
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := W) (β := ↥Y) (by simp [sizes.1,cy])
  let f (x : W) := (e x).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have empty : Routes.Placed c a b f (fun _ => f none) ∅ := by constructor <;> simp
  obtain ⟨g,placed,_,_⟩ := extend_paths (P := fun _ => ∅) (L := fun _ => ∅) empty
    (by simp [Clear]) (fun i _ => rich _ (e _).property _ (e _).property
      (fun h => no_loop i (inj h))) (by intros; simp [sizes.1,sizes.2.1]) univ (empty_subset _)
  exact realize_copy sym inj placed

set_option maxHeartbeats 1500000 in
theorem medium_pool (H : Field c S B m A k)
    (R : Pool c S B m k 40 (10^200) d T {z}) :
    Graph.Copy c univ Target := by
  have sym := H.caps.sym
  obtain ⟨dx,dy⟩ := ends H R.sub
  obtain ⟨dp,dm,_,_⟩ := bounds H R
  let X := T \ sel T (fun t => t.2 = z)
  have xt : X ⊆ T := sdiff_subset
  have area : (10^12)^5*(10^12*(4*d)) ≤ X.card := by
    have small : (sel T (fun t => t.2 = z)).card ≤ d := (dy.2 _).trans dm
    have room : T.card ≤ X.card+(sel T (fun t => t.2 = z)).card := card_le_card_sdiff_add_card
    have power : (10^12)^5*(10^12*(4*d)) + d ≤ 10^200*d := by
      rw [← mul_assoc,← mul_assoc,← Nat.succ_mul]
      apply Nat.mul_le_mul_right
      decide
    have high := power.trans R.big
    omega
  rcases sparse_first (c := c) (q := 40) (by decide : 1 ≤ 10^12) area with
    cl|⟨u,du,Y,yx,sz,thin⟩
  · exact all_rich sym cl
  have p : 1 ≤ u := by omega
  have yt := yx.trans xt
  have data (t) (ht : t ∈ Y) := rec_mem R.sub (yt ht)
  have cx (i) : count Y (fun t => t.1 = i) ≤ u :=
    (csub yt (fun _ _ e => e)).trans ((dx.2 i).trans (by omega))
  have cy (i) : count Y (fun t => t.2 = i) ≤ u :=
    (csub yt (fun _ _ e => e)).trans ((dy.2 i).trans (by omega))
  have tiny (t) (ht : t ∈ Y) {f : V × V → V} (l : bounded S T f (k*m)) :
      count Y (fun r => c t.1 (f r) ∈ B) ≤ u :=
    (csub yt (fun _ _ e => Or.inr e)).trans ((small_loss H R (data _ ht).1 l).trans (by omega))
  refine route_switch (T := Y) (z := z) (B := B) (p := Prod.fst) (m := Prod.snd)
    sym p sz.ge cx cy ?_ ?_ (fun r h => tiny r h dx) (fun r h => tiny r h dy)
    ?_ thin ?_ ?_
  · intro r h
    have a := data r h
    exact ⟨R.cross z (mem_singleton_self _) r (yt h),fun e =>
      (mem_sdiff.mp (yx h)).2 (mem_sel.mpr ⟨yt h,e⟩),a.2.2⟩
  · intro i
    exact (csub yt (fun _ _ e => e)).trans ((marked H R i).trans (by omega))
  · intro i
    have le : 2*d ≤ u := by omega
    exact (mass_mono yt Subset.rfl).trans ((lifted H R i).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul le le)))
  · intro r hr i
    exact (csub yt (fun _ _ e => e)).trans ((R.light r (yt hr) i).trans du)
  intro l h
  obtain ⟨v,hv⟩ := h
  let Z := sel Y (fun r => d < batch c Prod.fst T r.1 (c v r.2))
  have small : Z.card ≤ 2*d := (csub yt (fun _ _ e => e)).trans (diag_loss H R v)
  refine ⟨Z,fun _ h => (mem_sel.mp h).1,by omega,fun r hr no => .inl ?_⟩
  rw [hv r]
  apply le_trans _ (show d ≤ u by omega)
  apply le_trans (csub yt (fun _ _ e => e))
  exact le_of_not_gt (fun e => no (mem_sel.mpr ⟨hr,e⟩))

noncomputable def mediumCost := Port.limit (10^12) 40 1 (10^200) 5

theorem medium (H : Caps c S B m A)
    (cap : S.card ≤ A) (size : A*S.card ≤ m^3) (space : S.card^3 ≤ m^4)
    (clip : ∀ x ∈ S, (nbr c S B x).card ≤ 10^12*m)
    (many : mediumCost*m^2 ≤ mass c S B) : Graph.Copy c univ Target := by
  have field : Field c S B m A (10^12) := ⟨H,by decide,clip,cap,size,space⟩
  rcases obtain_pool (p := 1) (w := 5) (q := 40) (g := 10^200)
    field (by decide) many with cl|⟨d,T,I,ci,R⟩
  · exact all_rich H.sym cl
  obtain ⟨z,rfl⟩ := card_eq_one.mp ci
  exact medium_pool field R

end Rainbow.Pent
