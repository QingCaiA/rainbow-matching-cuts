import Rainbow.Sieve
/-! The same incidence estimate is applied to two different projections.
A clique of rich pairs can terminate the argument at any earlier step. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes.Port
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {m A k d q h : ℕ}
    {T U : Finset (V × V)}

def Clique (c : V → V → C) (S : Finset V) (q w : ℕ) :=
  ∃ I ⊆ S, I.card = w ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Rich c q x y


lemma sparse_aux {w L D : ℕ} (lp : 1 ≤ L)
    (sz : L^w*(L*D) ≤ T.card) :
    Clique c (T.image Prod.snd) q w ∨ ∃ d ≥ D, ∃ U ⊆ T, U.card = L*d ∧
      ∀ r ∈ U, reach c q U Prod.snd r.2 ≤ d := by
  induction w generalizing T with
  | zero => exact .inl ⟨∅,empty_subset _,by simp,by simp⟩
  | succ w ih =>
    let d := L^w*(L*D)
    rw [pow_succ',mul_assoc] at sz
    obtain ⟨Y,sy,cy⟩ := exists_subset_card_eq sz
    by_cases stop : ∀ r ∈ Y, reach c q Y Prod.snd r.2 ≤ d
    · have ge : D ≤ d := (Nat.le_mul_of_pos_left _ lp).trans
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos lp))
      exact .inr ⟨d,ge,Y,sy,cy,stop⟩
    push_neg at stop
    obtain ⟨r,hr,hi⟩ := stop
    let X := sel Y fun z => Rich c q r.2 z.2
    have xt : X ⊆ T := fun _ h => sy (mem_sel.mp h).1
    rcases ih (T := X) hi.le with ⟨I,sI,ci,g⟩|⟨e,de,U,ux,h⟩
    · have link (x) (hx : x ∈ I) : Rich c q r.2 x := by
        obtain ⟨z,hz,rfl⟩ := mem_image.mp (sI hx)
        exact (mem_sel.mp hz).2
      have no : r.2 ∉ I := fun h => distinct (link _ h) rfl
      refine .inl ⟨insert r.2 I,insert_subset (mem_image_of_mem _ (sy hr))
        (sI.trans (image_mono _ xt)),by rw [card_insert_of_not_mem no,ci],?_⟩
      intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
      · contradiction
      · exact link y hy
      · exact flip (link x hx)
      exact g x hx y hy ne
    exact .inr ⟨e,de,U,ux.trans xt,h⟩

lemma thin_lights (H : Field c S B m A k) (st : T ⊆ oriented c S B m)
    (P : Outside c S q (Rich c q)) {a : ℕ} (s : U ⊆ T)
    (light : ∀ r ∈ U, ¬ high c T Prod.fst a r.1)
    {x : V × V} (hx : x ∈ U) (low : reach c q T Prod.fst x.1 ≤ a) :
    U.card ≤ 2+(2*(q+2)+1)*(4*a)+a := by
  let R (r t : V × V) := Rich c q r.1 t.1
  let X := U \ sel T (R x)
  let g (r z : V × V) := c r.1 z.1
  have vs (r) (hr : r ∈ T) := (rec_mem st hr).1
  let Q : Outside g T (q+2) R := {
    L := fun r t => insert (c r.1 r.1) (insert (c t.1 t.1) (P.L r.1 t.1))
    size := fun r hr t ht => (card_insert_le ..).trans
      (Nat.add_le_add_right ((card_insert_le ..).trans (Nat.add_le_add_right
        (P.size _ (vs _ hr) _ (vs _ ht)) _)) _)
    hit := by
      intro r hr t ht no z hz _ _
      by_cases e : r.1 = z.1
      · exact .inr (.inl (mem_insert.mpr (.inl (congrArg (c r.1) e.symm))))
      by_cases f : t.1 = z.1
      · exact .inr (.inr (mem_insert_of_mem (mem_insert.mpr (.inl (congrArg (c t.1) f.symm)))))
      exact (P.hit _ (vs _ hr) _ (vs _ ht) no _ (vs _ hz) e f).imp_right
        (fun v => v.imp (fun h => mem_insert_of_mem (mem_insert_of_mem h))
          (fun h => mem_insert_of_mem (mem_insert_of_mem h))) }
  have xu : X ⊆ U := sdiff_subset
  have b := light_at (s := 4*a) (fun r t => H.caps.sym r.1 t.1) Q (xu.trans s)
    (show x ∈ X from mem_sdiff.mpr ⟨hx,fun h => distinct (mem_sel.mp h).2 rfl⟩)
    (fun _ h k => (mem_sdiff.mp h).2 (mem_sel.mpr ⟨s (xu h),k⟩)) (by
      intro r hr i
      apply le_trans _ (le_of_not_gt (fun z => light _ (xu hr) ⟨i,z⟩) :
        batch c Prod.fst T r.1 i ≤ 4*a)
      exact card_le_card fun _ h => mem_sel.mpr
        ⟨s (xu (mem_nbr.mp h).1),mem_singleton.mp (mem_nbr.mp h).2.2⟩)
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add b low)

lemma expense {a L : ℕ} (H : Field c S B m A k)
    (st : T ⊆ oriented c S B m) (P : Outside c S q (Rich c q))
    {f : V × V → V} (u : bounded S T f (k*m))
    (size : T.card ≤ L*a) (hd : 3*k*m^2 ≤ a) (large : L*(7*q*m^2) ≤ d) :
    count T (fun r => high c T f a r.1 ∧ reach c q T f r.2 ≤ a) ≤ d := by
  have kp := H.kp
  have mp := H.caps.pos
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a from lt_of_lt_of_le (by positivity) hd)
  apply (sieve H st u hd P).trans
  linarith only [Nat.mul_le_mul_right (7*q*m^2) size,Nat.mul_le_mul_right a large]

lemma rich_rows {p a : ℕ} (H : Field c S B m A k)
    (st : T ⊆ oriented c S B m) (P : Outside c S q (Rich c q))
    (size : T.card = width q*a) (hd : 3*k*m^2 ≤ a) (large : width q*(7*q*m^2) ≤ a)
    (row : rowsNeeded q p*(k*m) ≤ a) :
    rowsNeeded q p ≤ count S (fun x => a < reach c q T Prod.fst x) := by
  have kp := H.kp
  have mp := H.caps.pos
  have ap : 1 ≤ a := lt_of_lt_of_le (by positivity) hd
  obtain ⟨left,right⟩ := ends H st
  by_contra! no
  let J := sel S (fun x => a < reach c q T Prod.fst x)
  let Z := sel T fun r => high c T Prod.fst a r.1 ∧ reach c q T Prod.fst r.2 ≤ a
  have z : Z.card ≤ a := expense H st P left size.le hd large
  have low {v : V} (hv : v ∈ S) (n : v ∉ J) :
      reach c q T Prod.fst v ≤ a :=
    le_of_not_gt fun e => n (mem_sel.mpr ⟨hv,e⟩)
  have fee' := (Nat.mul_le_mul_right (k*m) no.le).trans row
  let U := T \ (Z ∪ (sel T fun r => r.2 ∈ J))
  have lost : T.card ≤ U.card + (a+a) := card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left ((card_union_le ..).trans
      (Nat.add_le_add z ((fiber right J).trans fee'))) _)
  have xu : ∃ x ∈ U, x.1 ∉ J := by
    by_contra! all
    have small : U.card ≤ a :=
      (card_le_card (show U ⊆ sel T (fun r => r.1 ∈ J) from
        fun _ h => mem_sel.mpr ⟨(mem_sdiff.mp h).1,all _ h⟩)).trans ((fiber left J).trans fee')
    unfold width at size
    linarith only [ap,size,lost,small,Nat.zero_le (q*a)]
  obtain ⟨x,hx,l⟩ := xu
  have sub : U ⊆ T := sdiff_subset
  have li (r) (hr : r ∈ U) : ¬ high c T Prod.fst a r.1 := by
    intro bad
    obtain ⟨rt,n⟩ := mem_sdiff.mp hr
    exact n (mem_union_left _ (mem_sel.mpr ⟨rt,bad,low (right.1 _ rt)
      (fun e => n (mem_union_right _ (mem_sel.mpr ⟨rt,e⟩)))⟩))
  have b := thin_lights H st P sub li hx (low (left.1 _ (sub hx)) l)
  unfold width at size
  linarith only [ap,b,size,lost,Nat.zero_le (q*a)]

noncomputable def stretch (q p g : ℕ) := width q * (expansion q p*g)+1

noncomputable def base (k q p g : ℕ) :=
  3*k + k^2 + (stretch q p g + width q)*(7*q) + rowsNeeded q p*k + 1

noncomputable def limit (k q p g w : ℕ) := 4*((stretch q p g)^w * stretch q p g * base k q p g)

structure Pool (c : V → V → C) (S : Finset V) (B : Finset C) (m k q g d : ℕ)
    (T : Finset (V × V)) (I : Finset V) : Prop where
  sub : T ⊆ oriented c S B m
  big : g*d ≤ T.card
  rows : I ⊆ S
  cross : ∀ x ∈ I, ∀ r ∈ T, Rich c q x r.1
  light : ∀ r ∈ T, ∀ i, batch c Prod.snd T r.1 i ≤ 4*d
  scale : 3*k*m^2 ≤ d
  mult : (k*m)^2 ≤ d

theorem obtain_pool {p g w : ℕ} (H : Field c S B m A k) (gp : 1 ≤ g)
    (excess : limit k q p g w*m^2 ≤ mass c S B) :
    Clique c S q w ∨ ∃ d T, ∃ I : Finset V, I.card = p ∧ Pool c S B m k q g d T I := by
  let L := stretch q p g
  let D := base k q p g*m^2
  have lp : 1 ≤ L := by unfold L stretch; omega
  have sz : L^w*(L*D) ≤ (oriented c S B m).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    apply le_trans _ (excess.trans (oriented_mass H.caps))
    unfold D L limit
    ring_nf
    exact le_rfl
  rcases sparse_aux (c := c) (q := q) lp sz with ⟨I,si,gi⟩|⟨d,dd,R,sr,cr,po⟩
  · refine .inl ⟨I,?_,gi⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (si hx)
    exact (rec_mem (Subset.refl _) hz).2.1
  right
  have bills : 3*k*m^2 + (k*m)^2 + (L*(7*q*m^2)+width q*(7*q*m^2)) +
      rowsNeeded q p*k*m^2 + m^2 ≤ d := by
    apply le_trans _ dd
    unfold D L base
    ring_nf
    exact le_rfl
  have hd : 3*k*m^2 ≤ d := by omega
  obtain ⟨P⟩ := off_rich c S q
  have loss := expense H sr P (ends H sr).2 cr.le hd
    (show L*(7*q*m^2) ≤ d by omega)
  let Z := sel R fun r => high c R Prod.snd d r.1 ∧ reach c q R Prod.snd r.2 ≤ d
  let a := expansion q p*(g*d)
  have keep : width q*a ≤ (R \ Z).card := by
    have u := card_le_card_sdiff_add_card (s := R) (t := Z)
    change Z.card ≤ d at loss
    have e : R.card = width q*a+d := by rw [cr]; unfold L stretch a; ring
    omega
  obtain ⟨T,sT,cT⟩ := exists_subset_card_eq keep
  have tr : T ⊆ R := sT.trans sdiff_subset
  have da : d ≤ a := (Nat.le_mul_of_pos_left _ gp).trans
    (Nat.le_mul_of_pos_left _ (by unfold expansion width; positivity))
  have row : rowsNeeded q p*(k*m) ≤ a := by
    apply le_trans _ da
    have a' := Nat.mul_le_mul_left (rowsNeeded q p*k)
      (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) m)
    rw [← mul_assoc]
    omega
  have many := rich_rows H (tr.trans sr) P cT (hd.trans da)
    (show width q*(7*q*m^2) ≤ a by omega) row
  obtain ⟨Y,sy,cy⟩ := exists_subset_card_eq many
  have ty : T.card ≤ 2*width q*a := by rw [cT]; linarith only [Nat.zero_le (width q*a)]
  obtain ⟨I,si,ci,big⟩ := dense_pool (E := fun x (r : V × V) => Rich c q x r.1)
    cy ty (fun x hx => ((mem_sel.mp (sy hx)).2).trans_le (Nat.le_mul_of_pos_left _ (by decide)))
    (le_refl (expansion q p*(g*d)))
  let U := sel T fun r => ∀ x ∈ I, Rich c q x r.1
  have ur : U ⊆ R := fun _ h => tr (mem_sel.mp h).1
  refine ⟨d,U,I,ci,ur.trans sr,big.le,fun _ h => (mem_sel.mp (sy (si h))).1,
    fun x hx _ hr => (mem_sel.mp hr).2 _ hx,?_,hd,by omega⟩
  intro r hr i
  apply le_trans (csub ur (fun _ _ h => h))
  exact le_of_not_gt fun e => (mem_sdiff.mp (sT (mem_sel.mp hr).1)).2
    (mem_sel.mpr ⟨ur hr,⟨i,e⟩,po _ (ur hr)⟩)

end Rainbow.Routes.Port
