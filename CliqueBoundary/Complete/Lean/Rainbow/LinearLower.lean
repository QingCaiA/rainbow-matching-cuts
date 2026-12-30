import Rainbow.SplitFloor
import Rainbow.Extend
import Rainbow.Rich
import Rainbow.Crossing
import Rainbow.Simultaneous
/-! Linear lower bound at a single order. A bounded ordered vector is fixed
before the colouring. No monotonicity of success at separate orders is used. -/
noncomputable section
namespace Rainbow.Stairs
open Finset Routes Book
open scoped Classical
variable {k n m q l : ℕ}

lemma flat_table (hk : 1 ≤ k) (bd : n^2 ≤ k*m) (np : 1 ≤ n) :
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ m) := by
  let t := n.choose 2
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := t%k)
    (by rw [card_univ,Fintype.card_fin];exact (Nat.mod_lt _ hk).le)
  refine ⟨fun i => t/k + if i ∈ S then 1 else 0,?_,?_⟩
  · rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_ite_mem,
      univ_inter,sum_const,smul_eq_mul,mul_one,sz]
    exact Nat.div_add_mod t k
  have lt : t/k < m := (Nat.div_lt_iff_lt_mul hk).mpr (by
    rw [mul_comm];unfold t;linarith only [bd,twice n,np,Nat.zero_le (n.choose 2)])
  intro i;dsimp;split <;> omega

lemma rich_set {c : Fin n → Fin n → Fin k} (H : Caps c univ univ m m)
    (room : l*(width q*m+1) ≤ n) :
    ∃ U : Finset (Fin n), U.card = l ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Rich c q x y := by
  obtain ⟨O⟩ := off_rich c univ q
  let bad (x : Fin n) := univ \ sel univ (Rich c q x)
  have bound (x) : (bad x).card ≤ width q*m+1 := by
    have r := or_self_iff.mp (alternative H O (mem_univ x) (mem_univ x))
    have cut : bad x ⊆ insert x (nbr c univ univ x \ sel univ (Rich c q x)) := by
      intro u hu
      by_cases e : x = u
      · exact mem_insert.mpr (.inl e.symm)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_nbr.mpr ⟨mem_univ _,e,mem_univ _⟩,
        (mem_sdiff.mp hu).2⟩)
    exact (card_le_card cut).trans ((card_insert_le ..).trans (Nat.add_le_add_right r _))
  induction l with
  | zero => exact ⟨∅,by simp⟩
  | succ l ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨U,sz,links⟩ := ih (by omega)
    have small : (U.biUnion bad).card < (univ : Finset (Fin n)).card := by
      apply lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum (fun i _ => bound i)))
      rw [sum_const,smul_eq_mul,sz,card_univ,Fintype.card_fin];omega
    obtain ⟨v,_,out⟩ := not_subset.mp (show ¬univ ⊆ U.biUnion bad from fun e =>
      (not_le_of_gt small) (card_le_card e))
    have good (i) (hi : i ∈ U) : Rich c q i v := by
      by_contra h
      exact out (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_univ _,fun e => h (mem_sel.mp e).2⟩⟩)
    have fresh : v ∉ U := fun a => distinct (good v a) rfl
    refine ⟨insert v U,by rw [card_insert_of_not_mem fresh,sz],?_⟩
    intro i hi j hj e
    rcases mem_insert.mp hi with rfl|h <;> rcases mem_insert.mp hj with rfl|g
    · contradiction
    · exact flip (good _ g)
    · exact good _ h
    exact links _ h _ g e

variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}

noncomputable def divisor (_a _b : E → W) :=
  Fintype.card W * (width (Fintype.card W + 3*Fintype.card E) + 1) + 1

set_option linter.unusedVariables false in
theorem forced (ne : ∀ i, a i ≠ b i) (hk : (divisor a b)^2 ≤ k) :
    let n := divisor a b * (k/(divisor a b)^2)
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c univ (Adj a b) := by
  let D := divisor a b
  let m := k/D^2
  let n := D*m
  let q := Fintype.card W + 3*Fintype.card E
  have dp : 1 ≤ D := Nat.succ_pos _
  have sq : 1 ≤ D^2 := Nat.pow_pos dp
  have kp := sq.trans hk
  have mp : 1 ≤ m := (Nat.le_div_iff_mul_le sq).mpr (by rw [one_mul];exact hk)
  have np : 1 ≤ n := Nat.mul_pos dp mp
  have bound : n^2 ≤ k*m := by
    have p := Nat.mul_le_mul_right m (Nat.div_mul_le_self k (D^2))
    change m*D^2*m ≤ k*m at p
    unfold n; linarith only [p]
  obtain ⟨w,sz,small⟩ := flat_table kp bound np
  refine ⟨w,sz,any_budget kp w sz,fun c match' => ?_⟩
  have all (i) : mass c univ {i} ≤ 2*m := (match'.2 i).le.trans (Nat.mul_le_mul_left _ (small i))
  have H : Caps c univ univ m m := ⟨match'.1,mp,by nlinarith,all,fun i _ => all i⟩
  have room : Fintype.card W * (width q*m + 1) ≤ n := by
    change _ ≤ (Fintype.card W * (width q + 1) + 1) * m
    linarith only [Nat.mul_le_mul_left (Fintype.card W) mp,mp]
  obtain ⟨U,cu,rich⟩ := rich_set H room
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := W) (β := ↥U) (by simp [cu])
  let f (u : W) := (e u).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have empty : Routes.Placed c a b f (fun _ => (⟨0,np⟩ : Fin n)) ∅ := by constructor <;> simp
  obtain ⟨g,placed,_,_⟩ := extend_paths (a := a) (b := b) (f := f) (P := fun _ => ∅) (L := fun _ => ∅) empty
    (by simp [Clear]) (fun i _ => rich _ (e _).property _ (e _).property
      (fun h => ne i (inj h))) (by intros; simp [q]) univ (empty_subset _)
  exact realize_copy match'.1 inj placed

theorem linear (ne : ∀ i, a i ≠ b i) (ob : ¬Split a b) (hk : (divisor a b)^2 ≤ k) :
    ∃ N, IsLeast {m | Graph.Universal univ (Adj a b) k m} N ∧
      k < 2*divisor a b*N ∧ N ≤ 800000*k := by
  let D := divisor a b
  have dp : 1 ≤ D := Nat.succ_pos _
  have sq : 1 ≤ D^2 := Nat.pow_pos dp
  have up := upper ne ob (sq.trans hk)
  have ex : ∃ N, Graph.Universal univ (Adj a b) k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,Nat.find_min' ex up⟩
  obtain ⟨w,s,_,all⟩ := forced ne hk
  have h : D*(k/D^2) < Nat.find ex := by
    by_contra! h
    obtain ⟨c,s,m,no⟩ := Nat.find_spec ex _ h w s
    exact no (all c ⟨s,m⟩)
  have lo : 1 ≤ k/D^2 := (Nat.le_div_iff_mul_le sq).mpr (by rw [one_mul];exact hk)
  change k < 2*D*_
  linarith only [show k < k/D^2*D^2+D^2 from Nat.lt_div_mul_add sq,Nat.mul_le_mul_left (D^2) lo,
    Nat.mul_le_mul_left D h.le]

end Rainbow.Stairs
