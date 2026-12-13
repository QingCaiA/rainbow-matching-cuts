import Rainbow.Barrier
import Rainbow.ForkPool

/-! Small mass scale with an unbalanced cut. Even the square-root
pool size on both sides cannot be guaranteed by mass alone. -/
noncomputable section
namespace Rainbow.Routes.Barrier
open Finset Book
open scoped Classical

theorem no_full {V : Type*} [LinearOrder V] [DecidableEq V] {X Y S : Finset V} {u t q : ℕ}
    (h : X.card ≤ t) (lo : 1 ≤ u) (hi : u ≤ t+1) (hq : 4 ≤ q) :
    ¬ Full (Rich (tint X Y) q) S u t := by
  rintro ⟨U,_,big,all⟩
  have miss : ¬ U ⊆ X := fun z => not_le_of_gt big ((card_le_card z).trans h)
  obtain ⟨x,hx,out⟩ := not_subset.mp miss
  obtain ⟨I,xi,iu,ci⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (by simpa using lo : ({x} : Finset V).card ≤ u) (hi.trans big)
  apply not_le_of_gt (all I iu ci)
  apply le_trans _ h
  refine card_le_card fun y hy => ?_
  have r := (mem_sel.mp hy).2 x (xi (mem_singleton_self _))
  have z : Rich (tint X Y) 4 x y := fun L hl => r L (hl.trans hq)
  exact ((only_cross z).resolve_left (fun e => out e.1)).2


theorem lift_caps {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {x n b A : ℕ}
    (k : Caps c S B x n) (cap : n ≤ A) (ab : A ≤ b^2) (xb : x ≤ b) : Caps c S B b A :=
  ⟨k.sym,k.pos.trans xb,ab,fun i => (k.all i).trans (Nat.mul_le_mul_left _ cap),
    fun i hi => (k.small i hi).trans (Nat.mul_le_mul_left _ xb)⟩


theorem skew {V : Type*} [LinearOrder V] [DecidableEq V] {X Y S : Finset V} {b A : ℕ}
    (sx : X ⊆ S) (sy : Y ⊆ S) (dis : Disjoint X Y)
    (pos : 1 ≤ X.card) (sq : S.card ≤ X.card^2) (big : S.card ≤ 2*Y.card)
    (cap : S.card ≤ A) (ab : A ≤ b^2) (xb : X.card ≤ b) :
    Caps (tint X Y) S (Y.image Sum.inr) b A ∧
    X.card*S.card ≤ mass (tint X Y) S (Y.image Sum.inr) ∧
    ∀ u t q, 1 ≤ u → u ≤ t+1 → X.card ≤ t → 4 ≤ q →
        ¬ Full (Rich (tint X Y) q) S u t := by
  obtain ⟨k,h,_,_⟩ := obstruction sx sy dis pos sq
  refine ⟨lift_caps k cap ab xb,?_,fun _ _ _ lo hi st hq => no_full st lo hi hq⟩
  apply le_trans _ h
  rw [mul_comm 2 X.card,mul_assoc]
  exact Nat.mul_le_mul_left _ big

theorem unbalanced (v m : ℕ) (pos : 1 ≤ m) (large : 2*m ≤ v) :
    let n := v^8
    let b := v^6
    let A := v^10
    let s := v^5
    n^3 = b^4 ∧ A*n = b^3 ∧ A = s*s ∧ n ≤ A ∧
    ∃ X Y : Finset (Fin n), Disjoint X Y ∧ X.card = m*v^4 ∧
      Caps (tint X Y) univ (Y.image Sum.inr) b A ∧
      m*b^2 ≤ mass (tint X Y) univ (Y.image Sum.inr) ∧
      ∀ u t q, 1 ≤ u → u ≤ t+1 → s ≤ t → 4 ≤ q →
        ¬ Full (Rich (tint X Y) q) univ u t := by
  let n := v^8
  let b := v^6
  let A := v^10
  let s := v^5
  have vp : 1 ≤ v := by omega
  have na : n ≤ A := pow_le_pow_right₀ vp (by decide)
  have ab : A ≤ b^2 := by unfold A b; rw [← pow_mul]; exact pow_le_pow_right₀ vp (by decide)
  have bound : 2*(m*v^4) ≤ n := by
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right _ large).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ vp (by decide)
  have xs : m*v^4 ≤ s := by
    unfold s; rw [pow_succ' v 4]; exact Nat.mul_le_mul_right (v^4) (by omega : m ≤ v)
  have xb : m*v^4 ≤ b := xs.trans (pow_le_pow_right₀ vp (by decide))
  have sq : n ≤ (m*v^4)^2 := by
    rw [mul_pow,← pow_mul]; exact Nat.le_mul_of_pos_left (v^8) (Nat.pow_pos pos)
  obtain ⟨X,_,cx⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := m*v^4)
    (by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨Y,sub,cy⟩ := exists_subset_card_eq (s := Xᶜ) (n := n-m*v^4)
    (by rw [card_compl,Fintype.card_fin,cx])
  have xy : Disjoint X Y := disjoint_left.mpr fun _ u w => mem_compl.mp (sub w) u
  have un : (univ : Finset (Fin n)).card = n := by rw [card_univ,Fintype.card_fin]
  have cost : m*b^2 = X.card * (univ : Finset (Fin n)).card := by
    rw [cx,un]; unfold b n; ring
  have result := skew (subset_univ X) (subset_univ Y) xy
    (by rw [cx]; exact Nat.mul_pos pos (Nat.pow_pos vp)) (by rw [un,cx]; exact sq)
    (by omega) (un.le.trans na) ab (cx.le.trans xb)
  dsimp only
  refine ⟨?_,?_,?_,na,X,Y,xy,cx,result.1,cost.le.trans result.2.1,
    fun _ _ _ lo hi st hq => result.2.2 _ _ _ lo hi (cx.le.trans (xs.trans st)) hq⟩ <;> ring

end Rainbow.Routes.Barrier
