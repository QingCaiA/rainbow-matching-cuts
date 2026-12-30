import Rainbow.Medium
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


lemma via {R : Type*} {T : Finset R} (f : R → V) (g : R → Prop)
    (X : Finset V) (inside : ∀ r ∈ T, f r ∈ X)
    (fd : ∀ x ∈ X, count T (fun r => g r ∧ f r = x)*d ≤ M) :
    count T g*d ≤ X.card*M := by
  have bd := sum_le_sum fd
  rw [← sum_mul,swap_count X T (fun x r => g r ∧ f r = x),sum_const,smul_eq_mul] at bd
  apply le_trans _ bd
  apply Nat.mul_le_mul_right
  unfold count
  calc
    _ = ∑ _ ∈ sel T g, (1 : ℕ) := (by simp)
    _ ≤ _ := by
      apply le_trans _ (sum_le_sum_of_subset (show sel T g ⊆ T from fun _ h => (mem_sel.mp h).1))
      exact sum_le_sum fun r h => card_pos.mpr ⟨f r,mem_sel.mpr
        ⟨inside _ (mem_sel.mp h).1,(mem_sel.mp h).2,rfl⟩⟩

lemma tagged {I : Type*} {W : Finset I} {e : I → V} {F : Finset C} {P : I → Prop}
    {G : V → C → Prop} (A' : Finset V) (inside : ∀ r ∈ W, e r ∈ A')
    (hit : ∀ r ∈ W, P r → ∃ i ∈ F, G (e r) i)
    (mono : Set.InjOn e ↑(sel W P)) (cost : ∀ i ∈ F, count A' (fun x => G x i)*d ≤ M) :
    count W P*d ≤ F.card*M := by
  let T := F.biUnion fun i => sel A' (fun x => G x i)
  have cut : count W P ≤ T.card := by
    apply card_le_card_of_injOn e _ mono
    intro r hr
    obtain ⟨u,p⟩ := mem_sel.mp hr
    obtain ⟨i,hi,h⟩ := hit r u p
    exact mem_biUnion.mpr ⟨i,hi,mem_sel.mpr ⟨inside _ u,h⟩⟩
  apply le_trans (Nat.mul_le_mul_right d (cut.trans card_biUnion_le))
  rw [sum_mul]
  exact times _ _ cost

structure Rows (c : V → V → C) (S : Finset V) (B : Finset C) (m A D : ℕ) : Prop where
  sym : ∀ x y, c x y = c y x
  short : S.card ≤ A
  all : ∀ i, mass c S {i} ≤ 2*A
  small : ∀ i ∈ B, mass c S {i} ≤ 2*m
  clip : ∀ x ∈ S, (nbr c S B x).card ≤ D

variable (H : Rows c S B m A D)
include H

lemma tall {f : V × V → V} (u : bounded S T f p) (d : ℕ) (i : C) :
    count S (fun x => d < batch c f T x i)*d ≤ 3*A*p := by
  have atv (v) (hv : v ∈ S) :
      count S (fun x => c x v = i) ≤ (nbr c S {i} v).card+1 := by
    apply le_trans _ (card_insert_le v (nbr c S {i} v))
    apply card_le_card
    intro x hx
    obtain ⟨sx,e⟩ := mem_sel.mp hx
    by_cases a : x = v
    · exact mem_insert.mpr (.inl a)
    exact mem_insert.mpr (.inr (mem_nbr.mpr
      ⟨sx,Ne.symm a,mem_singleton.mpr ((H.sym _ _).trans e)⟩))
  let Z := sel S (fun x => d < batch c f T x i)
  apply le_trans (below Z _ (fun _ h => (mem_sel.mp h).2.le))
  apply le_trans (sum_le_sum_of_subset (show Z ⊆ S from fun _ h => (mem_sel.mp h).1))
  unfold batch
  rw [swap_count S T (fun x r => c x (f r) = i)]
  apply le_trans (outside_sum (g := fun v => count S (fun x => c x v = i)) u.1 u.2)
  apply Nat.mul_le_mul_right
  apply le_trans (sum_le_sum atv)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mass_rows]
  have h := H.short
  have j := H.all i
  omega

lemma weigh {f : V × V → V} (t : bounded S T f D)
    (a : 3*A ≤ d) (b : D^2 ≤ d) (i : C) :
    mass (fun x y => c (f x) (f y)) T {i} ≤ 2*(d*d) := by
  have h (x) (_ : x ∈ S) : count S (fun z => c x z = i) ≤ (nbr c S {i} x).card+1 := by
    apply le_trans _ (card_insert_le x (nbr c S {i} x))
    apply card_le_card
    intro z hz
    obtain ⟨v,e⟩ := mem_sel.mp hz
    by_cases a : x = z
    · exact mem_insert.mpr (.inl a.symm)
    exact mem_insert.mpr (.inr (mem_nbr.mpr ⟨v,a,mem_singleton.mpr e⟩))
  have r (x) (hx : x ∈ T) :
      (nbr (fun x y => c (f x) (f y)) T {i} x).card ≤ ((nbr c S {i} (f x)).card+1)*D := by
    apply le_trans _ (Nat.mul_le_mul_right _ (h _ (t.1 _ hx)))
    apply le_trans _ (fiber t (sel S fun z => c (f x) z = i))
    exact card_le_card fun _ hz => mem_sel.mpr ⟨(mem_nbr.mp hz).1,mem_sel.mpr
      ⟨t.1 _ (mem_nbr.mp hz).1,mem_singleton.mp (mem_nbr.mp hz).2.2⟩⟩
  rw [mass_rows]
  apply le_trans (sum_le_sum r)
  rw [← sum_mul]
  apply le_trans (Nat.mul_le_mul_right _ (outside_sum
    (g := fun x => (nbr c S {i} x).card+1) t.1 t.2))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mass_rows, mul_assoc,← sq]
  have j : mass c S {i}+S.card ≤ d := by
    have y := H.short
    have x := H.all i
    omega
  exact (Nat.mul_le_mul j b).trans (by omega)

lemma small_row {f : V × V → V} (t : bounded S T f D)
    {x : V} (sx : x ∈ S) :
    count T (fun r => c x (f r) ∈ B) ≤ D+D^2 := by
  have e := (fiber t (nbr c S B x)).trans (Nat.mul_le_mul_right _ (H.clip _ sx))
  rw [sq]
  apply le_trans _ (unions (t.2 x) e)
  apply smaller
  intro r hr h
  exact or_iff_not_imp_left.mpr fun n => mem_nbr.mpr ⟨t.1 _ hr,Ne.symm n,h⟩

lemma double_diag (tx : bounded S T Prod.fst D) (ty : bounded S T Prod.snd (2*p))
    (byY : ∀ r ∈ T, r.2 ∈ Y) (bill : Y.card*p ≤ M)
    (cases' : bounded S T Prod.fst p ∨ (∀ r ∈ T, r.1 ∈ X) ∧ X.card*p ≤ M)
    (len : T.card = 10^12*d) (l : V → C) :
    count T (fun r => d < batch c Prod.fst T r.1 (l r.2) ∧
      d < batch c Prod.snd T r.2 (l r.2)) * d ≤ 10^14*A*M := by
  let G (r : V × V) := d < batch c Prod.fst T r.1 (l r.2) ∧ d < batch c Prod.snd T r.2 (l r.2)
  rcases cases' with small|⟨sub,fee⟩
  · apply le_trans _ (show Y.card * (3*A*p) ≤ 10^14*A*M from by
      linarith only [Nat.mul_le_mul_left A bill,Nat.zero_le (A*M)])
    apply via Prod.snd G Y byY
    intro y _
    apply le_trans _ (tall H small d (l y))
    apply Nat.mul_le_mul_right
    apply card_le_card_of_injOn Prod.fst
    · intro r hr
      obtain ⟨h,e,eq⟩ := mem_sel.mp hr
      exact mem_sel.mpr ⟨tx.1 _ h,eq ▸ e.1⟩
    exact fun _ h _ k e => Prod.ext e ((mem_sel.mp h).2.2.trans (mem_sel.mp k).2.2.symm)
  apply le_trans _ (show X.card * (10^12*(3*A*(2*p))) ≤ 10^14*A*M from by
    linarith only [Nat.mul_le_mul_left A fee,Nat.zero_le (A*M)])
  apply via Prod.fst G X sub
  intro x _
  let F := popular T (fun r => {c x r.1}) d
  have sz : F.card ≤ 10^12 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
    have a : F.card*(d+1) ≤ T.card*1 := pop_bound _ _ _ (by simp)
    rw [len] at a
    linarith only [a]
  apply le_trans _ (Nat.mul_le_mul_right (3*A*(2*p)) sz)
  apply tagged (G := fun v i => d < batch c Prod.snd T v i)
    S ty.1 _ _ (fun i _ => tall H ty d i)
  · intro r h q
    refine ⟨l r.2,mem_pop.mpr ?_,q.1.2⟩
    rw [← q.2]
    exact lt_of_lt_of_le q.1.1 (smaller (fun _ _ e => mem_singleton.mpr e.symm))
  exact fun _ h _ k e => Prod.ext ((mem_sel.mp h).2.2.trans (mem_sel.mp k).2.2.symm) e

end Rainbow.Pent
