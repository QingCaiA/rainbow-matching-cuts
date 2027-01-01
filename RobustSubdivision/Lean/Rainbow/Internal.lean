import Rainbow.LayerSieve
/-! Two reserved vertices on one four-pole core. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {θ : C} {T U : Finset (V × V)} {z : Bool → V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}


noncomputable def blockCost : ℕ := (10^100)^16
noncomputable def basis (m A D : ℕ) := 1+D+D^2+3*A+2*m

lemma price (p : ℕ) (positive : 1 ≤ p) (high : blockCost*p ≤ M) :
    ∃ d, p ≤ d ∧ 10^14*p*M ≤ d*d ∧ 2*((10^100)^6*(10^100*d)) ≤ M := by
  let u := 10^100
  let d := M / (2*u^7)
  have up : 1 ≤ u := by unfold u;decide
  have l : u^8*p ≤ d := by
    apply (Nat.le_div_iff_mul_le (show 0 < 2*u^7 by positivity)).mpr
    rw [show u^8*p*(2*u^7) = 2*u^15*p by ring]
    apply le_trans _ high
    change 2*u^15*p ≤ u^16*p
    rw [pow_succ' u 15]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold u; decide))
  have pd : p ≤ d := (Nat.le_mul_of_pos_left _ (Nat.pow_pos up)).trans l
  have v : M ≤ 4*u^7*d := by
    have h : M < d*(2*u^7)+2*u^7 := Nat.lt_div_mul_add (by positivity)
    linarith only [h,Nat.mul_le_mul_left (u^7) (positive.trans pd)]
  refine ⟨d,pd,?_,?_⟩
  · have y : 10^14*p*(4*u^7) ≤ d := by
      apply le_trans _ l
      rw [pow_succ' u 7]
      have f : 4*10^14 ≤ u := by unfold u;decide
      linarith only [Nat.mul_le_mul_right (u^7*p) f]
    exact (Nat.mul_le_mul_left _ v).trans (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ y)
  have h := Nat.mul_div_le M (2*u^7)
  change 2*u^7*d ≤ M at h
  change 2*(u^6*(u*d)) ≤ M
  linarith only [h]

variable (H : Rows c S B m A D) (F : Band c S B m D T Y p M)
include H F

set_option maxHeartbeats 1000000 in
lemma band_end (liveB : θ ∉ B) (zi : Function.Injective z) (ends' : ∀ r ∈ T, Ready c z r.1 ∧ Ready c z r.2)
    (cases' : bounded S T Prod.fst p ∨ (∀ r ∈ T, r.1 ∈ X) ∧ X.card*p ≤ M)
    (cost : 10^14*A*M ≤ d*d) (room : basis m A D ≤ d)
    (len : T.card = 10^12*d)
    (thin : ∀ r ∈ T, reach c 50 T Prod.fst r.1 ≤ d)
    (spread : ∀ r ∈ T, ∀ i, batch c Prod.snd T r.1 i ≤ d) :
    Safe c θ := by
  unfold basis at room
  have dd : D ≤ d := by omega
  have da : 3*A ≤ d := by omega
  have dp : 1 ≤ d := by omega
  have dx : D^2 ≤ d := by omega
  have data (r) (hr : r ∈ T) := rec_mem F.sub hr
  refine route_switch (p := Prod.fst) (m := Prod.snd) (B := B) (T := T) (z := z)
    liveB zi H.sym dp len.ge (fun v => (F.X.2 v).trans dd) (fun v => (F.Y'.2 v).trans dd)
    (fun r h => ⟨(ends' _ h).1,ready_away (ends' _ h).2,(data r h).2.2⟩)
    ?_ (fun r h => (small_row H F.X (data r h).1).trans (by omega))
    (fun r h => (small_row H F.Y' (data r h).1).trans (by omega))
    (weigh H F.X da dx) thin spread ?_
  · intro i
    by_cases hi : i ∈ B
    · apply le_trans _ ((H.small i hi).trans (by omega))
      apply card_le_card
      intro t ht
      obtain ⟨h,e⟩ := mem_sel.mp ht
      have u := data t h
      exact mem_pairs.mpr ⟨u.1,u.2.1,u.2.2.1,mem_singleton.mpr e⟩
    have q : sel T (fun t => c t.1 t.2 = i) = ∅ := eq_empty_iff_forall_not_mem.mpr
      fun t h => hi ((mem_sel.mp h).2 ▸ (data t (mem_sel.mp h).1).2.2.2)
    simp only [count,q,card_empty,Nat.zero_le]
  intro l h
  obtain ⟨v,hv⟩ := h
  let Z := sel T fun r => d < batch c Prod.fst T r.1 (c v r.2) ∧
    d < batch c Prod.snd T r.2 (c v r.2)
  have bill : Z.card*d ≤ d*d :=
    (double_diag H F.X F.cols F.cover F.bill cases' len (c v)).trans cost
  have price : Z.card ≤ d := Nat.le_of_mul_le_mul_right bill dp
  refine ⟨Z,fun _ h => (mem_sel.mp h).1,by omega,?_⟩
  intro r hr no
  rw [hv]
  by_cases y : d < batch c Prod.fst T r.1 (c v r.2)
  · exact .inr ⟨(ends' _ hr).2,le_of_not_gt (fun h => no (mem_sel.mpr ⟨hr,y,h⟩)),
      (small_row H F.Y' (data _ hr).2.1).trans (by omega),weigh H F.Y' da dx⟩
  exact .inl (le_of_not_gt y)

lemma band_half (liveB : θ ∉ B) (zi : Function.Injective z) (ends' : ∀ r ∈ T, Ready c z r.1 ∧ Ready c z r.2)
    (cases' : bounded S T Prod.fst p ∨ (∀ r ∈ T, r.1 ∈ X) ∧ X.card*p ≤ M)
    (size : M ≤ 2*T.card)
    (high : blockCost*(basis m A D+10000*Y.card*tip m) ≤ M) :
    Safe c θ := by
  obtain ⟨d,low,cost,room⟩ := price _ (by unfold basis; omega) high
  have dp : 1 ≤ d := by unfold basis at low;omega
  have da : 10^14*A*M ≤ d*d :=
    (Nat.mul_le_mul_right M (Nat.mul_le_mul_left (10^14)
      (show A ≤ basis m A D+10000*Y.card*tip m by unfold basis;omega))).trans cost
  rcases sparse_aux (c := c) (q := 50) (w := 6) (D := d) (by decide : 1 ≤ 10^100)
    (show (10^100)^6*(10^100*d) ≤ T.card by omega) with cl|⟨e,de,U,ut,sz,poor⟩
  · exact all_rich H.sym cl
  have bd : 10^14*A*M ≤ e*e := da.trans (Nat.mul_le_mul de de)
  have lose := screened H (F.down ut) bd (by omega) (dp.trans de) (by unfold basis at low;omega) poor
  let L := sel U (fun r => Port.high c U Prod.snd e r.1)
  let R := U \ L
  have ru : R ⊆ U := sdiff_subset
  have small : 10*L.card ≤ U.card := lose
  have save : U.card ≤ R.card + L.card := card_le_card_sdiff_add_card
  have ready : (10^12)^6*(10^12*(4*e)) ≤ R.card := by omega
  rcases sparse_first (q := 50) (c := c) (by decide : 1 ≤ 10^12) ready with
    cl|⟨f,fe,J,jr,big,thin⟩
  · exact all_rich H.sym cl
  have ju := jr.trans ru
  have jt := ju.trans ut
  have switch' : bounded S J Prod.fst p ∨ (∀ r ∈ J, r.1 ∈ X) ∧ X.card*p ≤ M :=
    cases'.imp (fun g => g.sub jt) (fun g => ⟨fun _ h => g.1 _ (jt h),g.2⟩)
  apply band_end H (F.down jt) liveB zi (fun _ h => ends' _ (jt h)) switch'
    (bd.trans (Nat.mul_le_mul (by omega : e ≤ f) (by omega))) (by omega) big thin
  intro r h i
  have quiet : ¬ Port.high c U Prod.snd e r.1 :=
    fun y => (mem_sdiff.mp (jr h)).2 (mem_sel.mpr ⟨ju h,y⟩)
  apply le_trans _ fe
  exact (csub ju (fun _ _ z => z)).trans (le_of_not_gt (fun v => quiet ⟨i,v⟩))

theorem band_bound (liveB : θ ∉ B) (zi : Function.Injective z) (ends' : ∀ r ∈ T, Ready c z r.1 ∧ Ready c z r.2)
    (no : ¬Safe c θ) (size : M = T.card) :
    M < blockCost*(basis m A D+10000*Y.card*tip m) := by
  let X := sel S (fun x => p < count T (fun r => r.1 = x))
  have bill : X.card*p ≤ M := by
    apply le_trans (below X _ (fun _ h => (mem_sel.mp h).2.le))
    rw [swap_count X T (fun x r => r.1 = x),size]
    apply le_trans _ (Nat.mul_one T.card).le
    exact times T 1 fun r _ => card_le_one.mpr fun _ h _ k =>
      (mem_sel.mp h).2.symm.trans (mem_sel.mp k).2
  let U := sel T fun r => r.1 ∈ X
  let Z := T \ U
  have ut : U ⊆ T := fun _ h => (mem_sel.mp h).1
  have zt : Z ⊆ T := sdiff_subset
  have sz : T.card ≤ Z.card + U.card := card_le_card_sdiff_add_card
  by_contra! wide
  by_cases h : M ≤ 2*U.card
  · exact no (band_half H (F.down ut) liveB zi (fun _ u => ends' _ (ut u))
      (.inr ⟨fun _ u => (mem_sel.mp u).2,bill⟩) h wide)
  have low : bounded S Z Prod.fst p := by
    refine ⟨(F.X.sub zt).1,?_⟩
    intro x
    rcases (sel Z fun r => r.1 = x).eq_empty_or_nonempty with nil|⟨r,hr⟩
    · simp [count,nil]
    obtain ⟨u,rfl⟩ := mem_sel.mp hr
    apply le_trans (csub zt (fun _ _ a => a))
    exact le_of_not_gt fun b => (mem_sdiff.mp u).2
      (mem_sel.mpr ⟨zt u,mem_sel.mpr ⟨F.X.1 _ (zt u),b⟩⟩)
  exact no (band_half (X := X) H (F.down zt) liveB zi (fun _ u => ends' _ (zt u)) (.inl low)
    (by omega) wide)

end Rainbow.Diamond
