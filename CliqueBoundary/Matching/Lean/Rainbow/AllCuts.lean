import Rainbow.RecordForce
import Rainbow.MatchOrders
import Rainbow.BoundaryEight

/-! Unconditional classification for finite loopless multigraphs.
The size of the deletion allowance is fixed before the colouring. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes.Port
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {m A k d q h : ℕ}
    {T U : Finset (V × V)}

open Filter
variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}
  {I P : Finset V} {K X : Finset W} {D J : Finset E} {F : Finset C}
  {f : W → V} {g : E → V}

noncomputable def charge (q h p w j : ℕ) := quota q h p w + 2*j + 2

theorem resilient [Fintype C] (H : Caps c S B m A)
    (ne : ∀ i, a i ≠ b i) (cut : MatchingCut a b K D)
    (big : 2*Fintype.card W + 5*Fintype.card E + F.card + 5 ≤ h)
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card + 1 ≤ q)
    (cap : S.card ≤ A) (size : A*S.card ≤ m^3) (space : S.card^3 ≤ m^4)
    (excess : charge q h K.card (Fintype.card W) P.card*m^2 < mass c S B)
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
  apply force (M.sub sub Subset.rfl) clean ne cut (by omega : _ ≤ h)
    (by omega : _ ≤ q) (n.trans cap) ((Nat.mul_le_mul_left _ n).trans size)
    ((Nat.pow_le_pow_left n _).trans space)
  have ml := masked_loss c Z S B
  have drop := remove_loss M S Subset.rfl P ∅
  simp only [sdiff_empty,card_empty,mul_zero,zero_mul,add_zero] at drop
  unfold charge at excess
  unfold Y at *
  linarith only [ml,loss,drop,excess,H.sq,Nat.mul_le_mul_left (2*P.card) (cap.trans H.sq)]

/-- The budget A is explicit. A single ordered vector works for every
realization and also for all choices of damage in the indicated ranges. -/
theorem robust (ne : ∀ i, a i ≠ b i) (cut : MatchingCut a b K D) (j : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊cubeScale k / L⌋₊
      let A := n^2/k+1
      ∃ w : Fin k → ℕ, n ≤ A ∧ (∀ i, w i ≤ A) ∧
        (∑ i, w i) = n.choose 2 ∧ (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c →
        ∀ (P : Finset (Fin n)) (F : Finset (Fin k)), P.card ≤ j → F.card ≤ j →
        ∀ Z : Fin n → Fin n → Prop, (∀ x y, Z x y ↔ Z y x) → volume univ Z ≤ 2*A →
          Surviving c a b Z P F := by
  let h := 2*Fintype.card W + 5*Fintype.card E + j + 5
  let q := Fintype.card W + 3*Fintype.card E + j + j + 1
  let R := charge q h K.card (Fintype.card W) j + 1
  have rp : 1 ≤ R := by unfold R; omega
  refine ⟨(16*R)^2,pow_pos (Nat.mul_pos (by decide) rp) _,?_⟩
  filter_upwards [scale_budget 1 R rp,eventually_ge_atTop 1] with k hk pos
  obtain ⟨_,m,A,w,B,ws,bp,sq,wa,wb,size,cap,space,_,_,eq,ex⟩ := hk
  subst A
  refine ⟨w,cap,wa,ws,any_budget pos w ws,?_⟩
  intro c hc P F hp hf Z sym loss
  have H : Caps c univ B m _ :=
    ⟨hc.1,bp,sq,fun i => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  apply resilient H ne cut (by unfold h; omega : _ ≤ h)
    (by unfold q; omega : _ ≤ q) (by simpa using cap) (by simpa using size)
    (by simpa using space) _ sym loss
  have e : charge q h K.card (Fintype.card W) P.card ≤ R := by unfold R charge; omega
  rw [mass_sum]
  have z : ∑ i ∈ B, mass c univ {i} = 2 * ∑ i ∈ B, w i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => hc.2 i
  rw [z]
  exact (Nat.mul_le_mul_right _ e).trans_lt (ex.trans_le (by omega))

theorem persist (ne : ∀ i, a i ≠ b i) (fit : Crown.Feasible a b) : Persistent a b := by
  obtain ⟨K,D,cut⟩ := cut_form.mp fit
  intro j
  obtain ⟨L,lp,H⟩ := robust ne cut j
  refine ⟨L,lp,?_⟩
  filter_upwards [H] with k hk
  obtain ⟨w,ok⟩ := hk
  exact ⟨_,w,ok⟩

theorem persistent_iff (ne : ∀ i, a i ≠ b i) :
    Persistent a b ↔ Crown.Feasible a b := by
  exact ⟨fun pass => by_contra fun no => pass.not_below ((Crown.log_upper ne no).below),
    persist ne⟩

theorem below_iff (ne : ∀ i, a i ≠ b i) :
    Crown.Below (Adj a b) ↔ ¬ Crown.Feasible a b :=
  ⟨fun small fit => (persist ne fit).not_below small,fun no => (Crown.log_upper ne no).below⟩

theorem middle_iff (ne : ∀ i, a i ≠ b i)
    {U : Finset W} (pos : U.Nonempty) (I : Finset E)
    (inside : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U) (busy : 2*U.card ≤ I.card) :
    Middle (Adj a b) ↔ Crown.Feasible a b := by
  refine ⟨?_,fun fit => (persist ne fit).middle ne pos I inside busy⟩
  rintro ⟨L,lp,mid⟩
  by_contra no
  obtain ⟨k,⟨N,least,lower,_⟩,M,least',upper⟩ := (mid.and ((below_iff ne).mpr no L)).exists
  have eq : N = M := least.unique least'
  subst M
  exact not_lt_of_ge ((div_lt_iff₀ (show 0 < (L : ℝ) by exact_mod_cast lp)).mp lower).le
    (by rwa [mul_comm] at upper)

theorem boundary_eight :
    Fintype.card Eight.V = 8 ∧ Fintype.card Eight.E = 18 ∧
    Simple Eight.a Eight.b ∧ Crown.Feasible Eight.a Eight.b ∧ ¬ SplitWood Eight.a Eight.b ∧
    Persistent Eight.a Eight.b ∧ Middle (Adj Eight.a Eight.b) := by
  obtain ⟨cv,fit,no⟩ := Eight.gap
  have ce : Fintype.card Eight.E = 18 := by simp [Eight.E,Eight.Tip,Fintype.card_sum]
  have pass := persist Eight.ne fit
  exact ⟨cv,ce,Eight.simple,fit,no,pass,pass.middle Eight.ne
    (univ_nonempty : (univ : Finset Eight.V).Nonempty) univ
    (fun _ _ => ⟨mem_univ _,mem_univ _⟩) (by simp [cv,ce])⟩

end Rainbow.Routes.Port
