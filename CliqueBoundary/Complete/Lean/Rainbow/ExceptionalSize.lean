import Rainbow.OpenColumns
import Rainbow.Priority
/-! Suppressing at most q points and q colours defines a minimum number
of open columns in each row. Use this number to order the leaves. -/
noncomputable section
open Finset
namespace Rainbow.Fans
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C] [Fintype V]
  {c : V → V → C} {S T W : Finset V} {q A s L r : ℕ} {z : V} {R : V → V → Prop}

omit [DecidableEq V] [DecidableEq C] in
lemma minimal (c : V → V → C) (T : Finset V) (q : ℕ) :
    ∃ (P : V → Finset V) (F : V → Finset C), (∀ x, (P x).card ≤ q) ∧
      (∀ x, (F x).card ≤ q) ∧
      ∀ x (P' : V → Finset V) (F' : V → Finset C), (P' x).card ≤ q → (F' x).card ≤ q →
        (liveAt c T P F x).card ≤ (liveAt c T P' F' x).card := by
  let J := sel (univ : Finset (Finset V × Finset C)) fun p => p.1.card ≤ q ∧ p.2.card ≤ q
  have h : J.Nonempty := ⟨(∅,∅),mem_sel.mpr ⟨mem_univ _,by simp⟩⟩
  have row (x : V) := exists_min_image J (fun t =>
    (liveAt c T (fun _ => t.1) (fun _ => t.2) x).card) h
  choose g sub min using row
  refine ⟨fun v => (g v).1,fun v => (g v).2,fun v => (mem_sel.mp (sub v)).2.1,
    fun v => (mem_sel.mp (sub v)).2.2,?_⟩
  intro x P' F' a b
  exact min x (P' x,F' x) (mem_sel.mpr ⟨mem_univ _,a,b⟩)

lemma small_from_square {p : ℕ} (sq : A ≤ s*s) (sp : 1 ≤ s)
    (h : p^2 ≤ 3*p*(q+1)*s + 20*(q+1)*(A+p)) : p ≤ 50*(q+1)*s := by
  by_contra! b
  have ps : s ≤ p := by linarith only [b,Nat.zero_le (q*s),Nat.zero_le s]
  have a := Nat.mul_le_mul_left (20*(q+1)) (sq.trans (Nat.mul_le_mul_right s ps))
  have d := Nat.mul_le_mul_left (20*(q+1)*p) sp
  have t := Nat.mul_lt_mul_of_pos_right b (sp.trans ps)
  linarith only [h,a,d,t,Nat.zero_le (p*q*s),Nat.zero_le (p*s)]

set_option maxHeartbeats 2000000 in
theorem size_bound (sym : ∀ x y, c x y = c y x)
    (top : ∀ i, mass c S {i} ≤ 2*A) (sq : A ≤ s*s) (sp : 1 ≤ s)
    (ts : T ⊆ S) (wp : 0 < W.card) (room : 2+2*r ≤ q)
    (dense : ∀ v ∈ T, W.card ≤ L*count W (R v))
    (fail : ∀ v ∈ T, ∀ U ⊆ W, (∀ j ∈ U, R v j) → W.card ≤ 2*L*U.card →
      Fails c v z T T R U r (4*L)) :
    T.card ≤ 4*L*(100*(q+1)*s+q) := by
  rcases T.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨P,F,ps,fs,least⟩ := minimal c T q
  let f (u) := (liveAt c T P F u).card
  have non : 0 < (∑ _ ∈ T, (1:ℕ)) := by simpa using card_pos.mpr h
  obtain ⟨v,hv,big⟩ := priority_pivot f non dense
  let U₀ := sel W (supported T R (fun _ => 1) L f v)
  have up : 0 < U₀.card := Nat.pos_of_ne_zero fun e => by
    change W.card ≤ 2*L*U₀.card at big
    rw [e,mul_zero] at big;omega
  obtain ⟨X,Y,U,x,y,sub,pos,rule⟩ := stop (fail v hv U₀ (fun _ h => (mem_sel.mp h).1)
    (fun _ h => (mem_sel.mp h).2.1) big) room
  let B := sel T fun u => f u ≤ f v ∧ Blocked c v T X Y u
  have t := priority_block f (T := T) (d := fun _ => 1) (v := v) (C := L)
    (R := R) (B := B) (pos up) (fun _ h => (mem_sel.mp (sub h)).2)
    (fun u h l g => mem_sel.mpr ⟨h,l,rule u h g⟩)
  simp only [sum_const,smul_eq_mul,mul_one] at t
  let P' (u) := if u=v then X else P u
  let F' (u) := if u=v then Y else F u
  have cap (u) : (P' u).card ≤ q := by unfold P';split <;> first | exact x | exact ps _
  have ink (u) : (F' u).card ≤ q := by unfold F';split <;> first | exact y | exact fs _
  let J := liveAt c T P' F' v
  let Z := B \ X
  have each (D : Finset V) (dz : D ⊆ Z) (side : D ⊆ J ∨ Disjoint D J) :
      D.card ≤ 50*(q+1)*s := by
    have info (u) (hu : u ∈ D) := mem_sel.mp (mem_sdiff.mp (dz hu)).1
    apply small_from_square sq sp
    apply open_limit sym top sq ts (fun _ a => (info _ a).1)
      (fun u _ => cap u) (fun u _ => ink u) hv _ _ side
    · intro u hu
      by_cases e : u=v
      · exact e ▸ le_refl (liveAt c T P' F' v).card
      have eq : liveAt c T P' F' u = liveAt c T P F u := by simp [liveAt,P',F',e]
      rw [eq]
      exact (info _ hu).2.1.trans (least v P' F' (cap v) (ink v))
    · intro u hu
      simp only [P',F',if_true]
      exact ⟨(mem_sdiff.mp (dz hu)).2,(info _ hu).2.2⟩
  have one := each (Z ∩ J) inter_subset_left (.inl inter_subset_right)
  have two := each (Z \ J) sdiff_subset (.inr sdiff_disjoint)
  have a := card_sdiff_add_card_inter Z J
  have b : B.card ≤ Z.card + X.card := card_le_card_sdiff_add_card
  exact t.trans (Nat.mul_le_mul_left _ (by linarith only [one,two,a,b,x]))

end Rainbow.Fans
