import Rainbow.BothEnds
/-! K₅ with a separate middle vertex on each edge. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Pent
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {T U : Finset (V × V)} {z : V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}


structure Band (c : V → V → C) (S : Finset V) (B : Finset C) (m D : ℕ)
    (T : Finset (V × V)) (Y : Finset V) (p M : ℕ) : Prop where
  sub : T ⊆ oriented c S B m
  X : bounded S T Prod.fst D
  Y' : bounded S T Prod.snd D
  cols : bounded S T Prod.snd (2*p)
  cover : ∀ r ∈ T, r.2 ∈ Y
  bill : Y.card*p ≤ M

lemma Band.down (F : Band c S B m D T Y p M) (ut : U ⊆ T) :
    Band c S B m D U Y p M :=
  ⟨ut.trans F.sub,F.X.sub ut,F.Y'.sub ut,F.cols.sub ut,fun _ h => F.cover _ (ut h),F.bill⟩

variable (H : Rows c S B m A D) (F : Band c S B m D T Y p M)
include H F

lemma charge (L : V → Finset C) (sl : ∀ y ∈ S, (L y).card ≤ 40)
    (cost : 10^14*A*M ≤ d*d) (bill : 10000*Y.card*tip m ≤ d) :
    10*count T (fun r => c r.1 r.2 ∈ L r.2 ∨
      ∃ i ∈ L r.2, d < batch c Prod.snd T r.1 i)*d ≤ d*d := by
  let P (r : V × V) := c r.1 r.2 ∈ L r.2 ∨ ∃ i ∈ L r.2, d < batch c Prod.snd T r.1 i
  let G (y x : V) (i : C) := (x ∈ nbr c S {i} y ∧ (nbr c S {i} y).card ≤ tip m) ∨
        d < batch c Prod.snd T x i
  have z (y) (i) : count S (fun x => G y x i)*d ≤ tip m*d+3*A*(2*p) := by
    have h : count S (fun x => x ∈ nbr c S {i} y ∧ (nbr c S {i} y).card ≤ tip m) ≤ tip m := by
      by_cases v : (nbr c S {i} y).card ≤ tip m
      · exact (card_le_card fun _ h => (mem_sel.mp h).2.1).trans v
      have nil : sel S (fun x => x ∈ nbr c S {i} y ∧ (nbr c S {i} y).card ≤ tip m) = ∅ :=
        eq_empty_iff_forall_not_mem.mpr fun _ h => v (mem_sel.mp h).2.2
      simp only [count,nil,card_empty,Nat.zero_le]
    apply le_trans (Nat.mul_le_mul_right d (unions h
      (le_refl (count S fun x => d < batch c Prod.snd T x i))))
    rw [add_mul]
    exact Nat.add_le_add_left (tall H F.cols d i) _
  have small (y) (_ : y ∈ Y) :
      count T (fun r => P r ∧ r.2 = y)*d ≤ 40*(tip m*d+3*A*(2*p)) := by
    by_cases hy : y ∈ S
    · apply le_trans _ (Nat.mul_le_mul_right _ (sl y hy))
      apply tagged (G := G y) S F.X.1 _ _ (fun i _ => z y i)
      · intro r hr h
        obtain ⟨a,e⟩ := h
        subst y
        rcases a with a|⟨i,a,b⟩
        · have t := rec_mem F.sub hr
          exact ⟨_,a,.inl ⟨mem_nbr.mpr ⟨t.1,t.2.2.1.symm,mem_singleton.mpr (H.sym _ _)⟩,
            (mem_sel.mp (F.sub hr)).2⟩⟩
        exact ⟨i,a,.inr b⟩
      exact fun _ h _ k e => Prod.ext e ((mem_sel.mp h).2.2.trans (mem_sel.mp k).2.2.symm)
    have nil : sel T (fun r => P r ∧ r.2 = y) = ∅ := eq_empty_iff_forall_not_mem.mpr
      (fun _ h => hy ((mem_sel.mp h).2.2 ▸ (rec_mem F.sub (mem_sel.mp h).1).2.1))
    simp [count,nil]
  have hit := via Prod.snd P Y F.cover small
  change 10*count T P*d ≤ _
  linarith only [hit,Nat.mul_le_mul_right d bill,Nat.mul_le_mul_left A F.bill,
    cost,Nat.zero_le (Y.card*tip m*d),Nat.zero_le (A*M)]

lemma screened (cost : 10^14*A*M ≤ d*d) (bill : 10000*Y.card*tip m ≤ d)
    (dp : 1 ≤ d) (delta : D+D^2 ≤ d)
    (thin : ∀ r ∈ T, reach c 40 T Prod.snd r.2 ≤ d) :
    10*count T (fun r => high c T Prod.snd d r.1) ≤ T.card := by
  obtain ⟨P⟩ := off_rich c S 40
  let Z := sel T (fun r => high c T Prod.snd d r.1)
  let hit (r t : V × V) := c r.1 r.2 ∈ P.L r.2 t.2 ∨
    ∃ i ∈ P.L r.2 t.2, d < batch c Prod.snd T r.1 i
  have low (r) (hr : r ∈ Z) : d ≤ count T (hit r) := by
    obtain ⟨u,i,hi⟩ := mem_sel.mp hr
    obtain ⟨sx,sy,ne,col⟩ := rec_mem F.sub u
    have diff : i ≠ c r.1 r.2 := by
      intro h
      have t : batch c Prod.snd T r.1 i ≤ d :=
        (smaller (fun _ _ e => (show c _ _ ∈ B from e.symm ▸ (h.symm ▸ col)))).trans
          ((small_row H F.Y' sx).trans delta)
      omega
    have up : batch c Prod.snd T r.1 i ≤ D+(D+(d+count T (hit r))) := by
      apply le_trans _ (unions (F.Y'.2 r.1) (unions (F.Y'.2 r.2)
        (unions (thin _ u) (le_refl (count T (hit r))))))
      apply smaller
      intro t ht h
      by_cases a : t.2 = r.1
      · exact .inl a
      by_cases b : t.2 = r.2
      · exact .inr (.inl b)
      by_cases full : Rich c 40 r.2 t.2
      · exact .inr (.inr (.inl full))
      have e := P.hit r.2 sy t.2 (F.Y'.1 _ ht) full r.1 sx ne.symm a
      rw [H.sym r.2,H.sym t.2,h] at e
      exact .inr (.inr (.inr ((e.resolve_left (Ne.symm diff)).imp_right
        (fun l => ⟨i,l,by omega⟩))))
    omega
  have price (t) (ht : t ∈ T) : 10*count Z (fun r => hit r t) ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ dp
    have less : count Z (fun r => hit r t) ≤ count T (fun r => hit r t) :=
      csub (show Z ⊆ T from fun _ h => (mem_sel.mp h).1) (fun _ _ h => h)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ less)).trans
      (charge H F (fun y => P.L y t.2) (fun y hy => P.size _ hy _ (F.Y'.1 _ ht)) cost bill)
  have t := below Z _ low
  rw [swap_count Z T hit] at t
  have l := sum_le_sum price
  rw [← mul_sum,sum_const,smul_eq_mul] at l
  apply Nat.le_of_mul_le_mul_right _ dp
  change 10*Z.card*d ≤ _
  linarith only [t,l]

end Rainbow.Pent
