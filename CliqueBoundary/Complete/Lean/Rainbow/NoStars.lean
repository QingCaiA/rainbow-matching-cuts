import Rainbow.StarJoin
/-! Three types of forbidden stars follow from the same actual no-copy assumption. -/
noncomputable section
open Finset
namespace Rainbow.Fans
open Routes Book
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {T X P U U₀ S G W' Y : Finset V} {F B J : Finset C}
    {r d A L m s h : ℕ} {v z : V} {R : V → V → Prop}

lemma enlarge (st : Arms c v z T X R U₀ r P F U) (tg : T ⊆ G) :
    Arms c v z G X R U₀ r P F U := by
  induction st with
  | start => exact .start
  | step _ row col leaf mid ne one two dif ih =>
    exact .step ih (tg row) col leaf mid ne one two dif

lemma used (st : Arms c v z T X R U₀ r P F U) :
    ∃ D ⊆ T, D.card ≤ r ∧ Arms c v z D X R U₀ r P F U := by
  induction st with
  | start => exact ⟨∅,empty_subset _,by simp,.start⟩
  | @step j y P F U i _ row col leaf mid ne one two dif ih =>
    obtain ⟨D,sub,sz,old⟩ := ih
    exact ⟨insert y D,insert_subset row sub,(card_insert_le ..).trans (by omega),
      .step (enlarge old (subset_insert _ _)) (mem_insert_self ..) col leaf mid ne one two dif⟩

variable (H : Caps c S B d A) (zs : z ∈ S) (cols : W' ⊆ nbr c S B z)
    (no : ¬Graph.Copy c univ (Target r))
include H zs cols no

lemma excludes (vz : v ≠ z)
    (large : 2*L*((4*L)^r*need r d) ≤ W'.card) (lp : 1 ≤ L)
    (sub : U₀ ⊆ W') (see : ∀ j ∈ U₀, Rich c (quota r) v j)
    (big : W'.card ≤ 2*L*U₀.card) :
    Fails c v z T X (Rich c (quota r)) U₀ r (4*L) := by
  intro P F U st sz
  have cap : need r d ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 1 ≤ 4*L) (n := r))
    exact (Nat.le_of_mul_le_mul_left (large.trans big) (by omega : 0 < 2*L)).trans sz
  have t := (counts st).2.2.trans sub
  exact no (star_join H zs vz st (t.trans cols) cap (fun _ h => see _ ((counts st).2.2 h))
    (fun _ _ _ a b => b _ a))

lemma excludes_fixed (vz : v ≠ z)
    (see : need r d + r*h ≤ count W' (Rich c (quota r) v))
    (all : ∀ u ∈ T, (W' \ sel W' (Rich c (quota r) u)).card ≤ h) :
    ∀ P F U, ¬Arms c v z T X (fun _ _ => True) ∅ r P F U := by
  intro P F U st
  obtain ⟨D,dt,sz,actual⟩ := used st
  let K (u) := W' \ sel W' (Rich c (quota r) u)
  let Z := sel W' (Rich c (quota r) v)
  let G := Z \ D.biUnion K
  have small : (D.biUnion K).card ≤ r*h :=
    card_biUnion_le.trans ((times D h (fun _ a => all _ (dt a))).trans (Nat.mul_le_mul_right _ sz))
  have avail : Z.card ≤ G.card + (D.biUnion K).card := card_le_card_sdiff_add_card
  have sub (j) (hj : j ∈ G) := mem_sel.mp (mem_sdiff.mp hj).1
  apply no
  apply star_join H zs vz actual (G := G) (fun _ h => cols (sub _ h).1) (by
      change need r d+r*h ≤ Z.card at see; omega) (fun _ h => (sub _ h).2)
  intro u hu j hj _
  by_contra bad
  exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr
    ⟨(sub _ hj).1,fun h => bad (mem_sel.mp h).2⟩⟩)

set_option maxHeartbeats 1400000 in
theorem rich_bill [Fintype V] (small : Window c S J m A)
    (sq : A ≤ s*s) (ceiling : s*s ≤ 4*A) (sp : 1 ≤ s) (ms : m ≤ s)
    (ts : T ⊆ S) (out : z ∉ T) (ys : Y ⊆ S) (thick : 4*(quota r+1+m) ≤ Y.card)
    (wp : 0 < W'.card) (lp : 1 ≤ L) (large : 2*L*((4*L)^r*need r d) ≤ W'.card)
    (dense : ∀ v ∈ T, W'.card ≤ L*count W' (Rich c (quota r) v))
    (wide : L*(need r d+r*h) ≤ W'.card)
    (all : ∀ u ∈ Y, (W' \ sel W' (Rich c (quota r) u)).card ≤ h) :
    (∑ v ∈ T, (nbr c S J v).card) ≤ 10000*L*(quota r+1)^2*A := by
  have diff (v) (hv : v ∈ T) : v ≠ z := fun e => out (e ▸ hv)
  apply exception_bill (Y := Y) (z := z) (r := r) (R := Rich c (quota r)) (T := T) (W := W') (L := L) small sq ceiling sp ms ts ys thick wp
    (by unfold quota;omega) dense
  · intro v hv U sub see big
    exact excludes H zs cols no (diff _ hv) large lp sub see big
  · intro v hv
    exact excludes_fixed H zs cols no (diff _ hv)
      (Nat.le_of_mul_le_mul_left (wide.trans (dense _ hv)) lp) all
  intro v hv big
  exact excludes (T := cutRows (clipped c S T J (quota r) m) (sizeAt c S J) v)
    (X := nbr c S J v) (U₀ := cutCols (clipped c S T J (quota r) m) W' (sizeAt c S J)
      (Rich c (quota r)) L v) H zs cols no (diff v (mem_sel.mp hv).1) large lp
    (fun _ h => (mem_sel.mp h).1) (fun _ h => (mem_sel.mp h).2.1) big

end Rainbow.Fans
