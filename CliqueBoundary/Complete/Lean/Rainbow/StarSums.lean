import Rainbow.Basic
import Mathlib.Data.Nat.Choose.Sum
/-! Partitioning the distinct sizes 0,...,N-1 into prescribed large totals.
Only four interior deletions are needed for the end of each part. -/
noncomputable section
namespace Rainbow.Stairs
open Finset
variable {S T : Finset ℕ} {Q N m r w : ℕ}

noncomputable def value (S : Finset ℕ) := ∑ i ∈ S, i
noncomputable def gaps (S : Finset ℕ) (d : ℕ) := range d \ S
def SparseGaps (Q : ℕ) (S : Finset ℕ) : Prop :=
  ∀ d ∈ S, 0 < (gaps S d).card →
    (gaps S d).card * Q + 4 * value S ≤ 4*Q + 100*d^2

lemma square_bound (top : ∀ x ∈ S, x ≤ m) : value S ≤ (m+1)*m := by
  have sz : S.card ≤ m+1 :=
    (card_le_card (show S ⊆ range (m+1) from fun x hx => mem_range.mpr
      (Nat.lt_succ_of_le (top x hx)))).trans (card_range _).le
  have h := sum_le_card_nsmul S id m top
  simpa [value] using h.trans (show S.card • m ≤ (m+1)*m by simpa using Nat.mul_le_mul_right m sz)

lemma prefix_cut (hs : S.Nonempty) (lo : 2*S.max' hs ≤ w)
    (left : w < value S) :
    ∃ T ⊆ S, ∃ m ∈ T, (∀ i ∈ T, i ≤ m) ∧
      (∀ i ∈ S, i ≤ m → i ∈ T) ∧
      ∃ r, 2*m ≤ r ∧ r ≤ 3*m ∧ w + value T = value S + r := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    let m := S.max' hs
    have hm := S.max'_mem hs
    by_cases h : w ≤ 3*m
    · exact ⟨S,Subset.rfl,m,hm,fun _ hi => S.le_max' _ hi,fun _ hi _ => hi,w,lo,h,add_comm ..⟩
    let U := S.erase m
    have eq : value S = m + value U := (add_sum_erase S (fun i => i) hm).symm
    have un : U.Nonempty := by
      rcases U.eq_empty_or_nonempty with e|e
      · have : value U = 0 := by simp [value,e]
        omega
      exact e
    have smaller : ∀ x ∈ U, x < m := fun x hx => lt_of_le_of_ne
      (S.le_max' x (mem_erase.mp hx).2) (mem_erase.mp hx).1
    have lt := smaller _ (U.max'_mem un)
    obtain ⟨T,tu,d,hd,td,init,r,a,b,c⟩ :=
      ih U (erase_ssubset hm) un (w := w-m) (by omega) (by omega)
    have dm := smaller _ (tu hd)
    exact ⟨T,tu.trans (erase_subset _ _),d,hd,td,
      fun i hi g => init i (mem_erase.mpr ⟨by omega,hi⟩) g,r,a,b,by omega⟩

lemma two_terms (hm : m ∈ T) (large : 1000 ≤ m)
    (few : 100*(gaps T m).card ≤ m) (F : Finset ℕ) (sf : F.card ≤ 2)
    (low : m ≤ r) (up : 2*r ≤ 3*m+1) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ a ∉ F ∧ b ∉ F ∧ m ≤ 5*a ∧ m ≤ 5*b ∧ a+b=r := by
  let J := range (3*m/4) \ range ((m+1)/2)
  let B := (gaps T m ∪ F) ∪ {r/2}
  have sz : J.card = 3*m/4 - (m+1)/2 := by
    rw [show J = _ from rfl,card_sdiff (range_mono (by omega : (m+1)/2 ≤ 3*m/4)),
        card_range,card_range]
  have sb : B.card ≤ (gaps T m).card+2+1 :=
    (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add_left sf _)) (by simp))
  have notall : ¬ J ⊆ B ∪ B.image (fun b => r-b) := by
    intro h
    have c := (card_le_card h).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_image_le _))
    omega
  obtain ⟨a,ha,e⟩ := not_subset.mp notall
  simp only [J,mem_sdiff,mem_range] at ha
  have aout : a ∉ B := fun g => e (mem_union_left _ g)
  have bout : r-a ∉ B := fun g => e (mem_union_right _
    (mem_image.mpr ⟨r-a,g,by omega⟩))
  have use (x) (le : x ≤ m) (out : x ∉ B) : x ∈ T ∧ x ∉ F ∧ x ≠ r/2 := by
    simp only [B,gaps,mem_union,mem_sdiff,mem_range,mem_singleton,not_or] at out
    rcases le.eq_or_lt with e|h
    · exact ⟨e.symm ▸ hm,out.1.2,out.2⟩
    exact ⟨by_contra fun n => out.1.1 ⟨h,n⟩,out.1.2,out.2⟩
  obtain ⟨at',af,ad⟩ := use a (by omega) aout
  obtain ⟨bt,bf,_⟩ := use _ (by omega) bout
  exact ⟨a,at',r-a,bt,by omega,af,bf,by omega,by omega,by omega⟩

lemma four_terms (hm : m ∈ T) (large : 1000 ≤ m)
    (few : 100*(gaps T m).card ≤ m) (lo : 2*m ≤ r) (hi : r ≤ 3*m) :
    ∃ F ⊆ T, F.card = 4 ∧ value F = r ∧ ∀ i ∈ F, m ≤ 5*i := by
  obtain ⟨a,u,b,v,ab,_,_,ha,hb,h⟩ := two_terms (r := r/2) hm large few ∅ (by simp)
    (by omega) (by omega)
  obtain ⟨c,x,d,y,cd,e,f,hc,hd,g⟩ := two_terms (r := r-r/2) hm large few {a,b}
    ((card_insert_le ..).trans (by simp)) (by omega) (by omega)
  simp only [mem_insert,mem_singleton,not_or] at e f
  refine ⟨{c,d,a,b},by simp [insert_subset_iff,x,y,u,v],?_,?_,?_⟩
  · simp [cd,e.1,e.2,f.1,f.2,ab]
  · simp [value,cd,e.1,e.2,f.1,f.2,ab]
    omega
  simp [hc,hd,ha,hb]

set_option maxHeartbeats 1200000 in
lemma remove_total (cap : ∀ i ∈ S, i < N) (room : 100000*N ≤ Q)
    (good : SparseGaps Q S) (minw : Q ≤ w) (more : w + Q ≤ value S) (pos : 0 < Q) :
    ∃ D ⊆ S, value S = w + value D ∧ SparseGaps Q D := by
  have hs : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with e|e
    · simp [e,value] at more; omega
    exact e
  have lm := cap _ (S.max'_mem hs)
  obtain ⟨T,ts,m,hm,top,init,r,lo,hi,bal⟩ := prefix_cut hs (w := w) (by omega) (by omega)
  have mn := cap _ (ts hm)
  have sq := square_bound top
  have large : 1000 ≤ m := by
    by_contra! small
    have g := Nat.mul_le_mul_right (m+1) small.le
    rw [mul_comm m] at g
    omega
  have same (d) (h : d ≤ m) : gaps T d = gaps S d := by
    ext i
    simp only [gaps,mem_sdiff,mem_range]
    exact ⟨fun e => ⟨e.1,fun u => e.2 (init i u (by omega))⟩,fun e => ⟨e.1,fun u => e.2 (ts u)⟩⟩
  have few : 100*(gaps T m).card ≤ m := by
    rw [same m le_rfl]
    by_cases hp : 0 < (gaps S m).card
    · have b := good m (ts hm) hp
      apply Nat.le_of_mul_le_mul_right _ pos
      have x := Nat.mul_le_mul_left m (show 100000*m ≤ Q by omega)
      have y := Nat.mul_le_mul_right Q large
      linarith only [x,y,b,Nat.zero_le (value S),Nat.zero_le Q]
    omega
  obtain ⟨F,ft,sz,fr,base⟩ := four_terms hm large few lo hi
  let D := T \ F
  have td : D ⊆ T := sdiff_subset
  have split : value D + value F = value T := sum_sdiff ft
  have eq : value S = w + value D := by omega
  refine ⟨D,td.trans ts,eq,?_⟩
  intro d hd hp
  have dt := top d (td hd)
  have bound : gaps D d ⊆ gaps S d ∪ F := by
    rw [← same d dt]
    intro a hx
    simp only [gaps,D,mem_sdiff,mem_union] at hx ⊢
    tauto
  have cost := (card_le_card bound).trans (card_union_le ..)
  by_cases b : 0 < (gaps S d).card
  · have s := good d (ts (td hd)) b
    have a := Nat.mul_le_mul_right Q cost
    rw [sz] at a
    linarith only [s,a,eq,minw]
  have high : m ≤ 5*d := by
    obtain ⟨x,hx⟩ := card_pos.mp hp
    have g := (mem_range.mp (mem_sdiff.mp hx).1)
    have xf : x ∈ F := (mem_union.mp (bound hx)).resolve_left
      (fun h => b (card_pos.mpr ⟨x,h⟩))
    have a := base x xf
    omega
  have tiny : value D ≤ 25*d^2 := by
    have ux : m+1 ≤ 5*d := by
      obtain ⟨x,hx⟩ := card_pos.mp hp
      have g := (mem_range.mp (mem_sdiff.mp hx).1)
      have xf : x ∈ F := (mem_union.mp (bound hx)).resolve_left
        (fun h => b (card_pos.mpr ⟨x,h⟩))
      have a := base x xf
      omega
    have xx := Nat.mul_le_mul ux high
    linarith only [sq,split,xx,Nat.zero_le (value F)]
  exact Nat.add_le_add (Nat.mul_le_mul_right Q (by omega)) (by linarith only [tiny])

theorem divide {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ) (I : Finset (Fin k))
    (cap : ∀ i ∈ S, i < N) (room : 100000*N ≤ Q) (pos : 0 < Q)
    (good : SparseGaps Q S) (size : ∀ i ∈ I, Q ≤ w i)
    (total : (∑ i ∈ I, w i) = value S) :
    ∃ p : ℕ → Fin k, ∀ i, (∑ j ∈ S, if p j = i then j else 0) =
      if i ∈ I then w i else 0 := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    rw [sum_empty] at total
    refine ⟨fun _ => ⟨0,hk⟩,fun i => ?_⟩
    unfold value at total
    by_cases e : (⟨0,hk⟩ : Fin k) = i <;> simp [e,total.symm]
  | @insert a I fresh ih =>
    rw [sum_insert fresh] at total
    rcases I.eq_empty_or_nonempty with nil|⟨i,hi⟩
    · subst I
      simp only [sum_empty,add_zero,value] at total
      refine ⟨fun _ => a,fun i => ?_⟩
      by_cases e : a=i
      · subst i; simp [total]
      simp [e,Ne.symm e]
    have other : Q ≤ ∑ j ∈ I, w j := (size i (mem_insert_of_mem hi)).trans
      (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi)
    obtain ⟨D,ds,split,gd⟩ := remove_total cap room good (size a (mem_insert_self ..)) (by omega) pos
    obtain ⟨f,hf⟩ := ih (S := D) (fun j hj => cap j (ds hj)) gd
      (fun j hj => size j (mem_insert_of_mem hj)) (by omega)
    have rem : (∑ j ∈ S \ D, j) = w a := by
      have h : value (S \ D) + value D = value S := sum_sdiff ds
      unfold value at *
      omega
    refine ⟨fun j => if j ∈ D then f j else a,fun b => ?_⟩
    rw [← sdiff_union_of_subset ds,sum_union sdiff_disjoint]
    have piece : (∑ j ∈ S \ D, if (if j ∈ D then f j else a) = b then j else 0) =
        (∑ j ∈ S \ D, if a = b then j else 0) := by
      exact sum_congr rfl fun j hj => by rw [if_neg (mem_sdiff.mp hj).2]
    have rest : (∑ j ∈ D, if (if j ∈ D then f j else a) = b then j else 0) =
        (∑ j ∈ D, if f j = b then j else 0) := by
      exact sum_congr rfl fun j hj => by rw [if_pos hj]
    rw [piece,rest,hf]
    by_cases e : a = b
    · subst b; simp [rem,fresh]
    simp [e,Ne.symm e]

end Rainbow.Stairs
