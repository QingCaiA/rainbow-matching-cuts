import Rainbow.Reservoir

/-!
The shrinking sets and the regular-row incidence bound are adapted from
Profile and Estimate. Here a concentration exception costs only K*b,
independent of the current scale. Recording the number of nontrivial
stages removes a factor of sqrt(n/b) from the exceptional-row charge.
-/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T : Finset V} {B : Finset C} {b A q K n t r : ℕ} {R : V → V → Prop} {d : V → ℕ}

private lemma clip_potential (u v b A d e K : ℕ)
    (hp : 0 < b) (h : 4*v ≤ u) (h' : b ≤ u)
    (old : b*(v+b)*e ≤ v*K*A) (inc : 8*u*d ≤ K*A) :
    b*(u+b)*(d+e) ≤ u*K*A := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v+b by omega)
  have a : (v+b)*(u+b)*d ≤ (u-v)*K*A := by
    calc
      _ ≤ (2*u)*(2*u)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (u-v)*(8*u*d) := by
        have : u ≤ 2*(u-v) := by omega
        linarith only [Nat.mul_le_mul_right (u*d) this]
      _ ≤ _ := by rw [mul_assoc (u-v) K]; exact Nat.mul_le_mul_left _ inc
  have eq : (u-v)+v = u := Nat.sub_add_cancel (by omega)
  linarith only [Nat.mul_le_mul_left b a,Nat.mul_le_mul_left (u+b) old,
    congrArg (fun z : ℕ => z*b*K*A) eq]

private lemma clip_add {x y z u v w l : ℕ} (e : x ≤ y+z) (d : y ≤ l+w)
    (p : v+w ≤ u) : x-u ≤ l+(z-v) := by omega

/-- The penalty in front of t comes from the number of shrinking steps. -/
theorem clipped_layers (H : Caps c S B b A) {E : V → V → Prop} (P : Outside c S q E)
    (diag : ∀ x, ¬ E x x) (thin : Control E S q b t d)
    (budget : ∑ x ∈ S, d x ≤ b^2) (big : t ≤ b) (cap : S.card ≤ A)
    (clip : ∀ x ∈ S, (nbr c S B x).card ≤ K*b) (sub : T ⊆ S) :
    ∃ U ⊆ T, U.card ≤ width q*b ∧ ∃ (D : V → Finset C) (l : ℕ),
      l^2*b ≤ 4*T.card ∧ (∀ x ∈ S, (D x).card ≤ 2*width q*q*l) ∧
      b*(T.card+b)*((∑ x ∈ S, count (T \ U)
        (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x)) -
        (l*(t*(K*b)) + credit S q d T.card)) ≤ T.card*rate q*(A*S.card) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases sm : T.card ≤ width q*b
    · exact ⟨T,Subset.rfl,sm,fun _ => ∅,0,by simp,by simp,by simp [count,sel]⟩
    let M := width q
    let a := T.card/M
    have pm : 1 ≤ M := by unfold M width; omega
    have ab : b ≤ a := (Nat.le_div_iff_mul_le pm).mpr (by rw [mul_comm]; exact (not_le.mp sm).le)
    have pa := H.pos.trans ab
    have lo : M*a ≤ T.card := Nat.mul_div_le _ _
    have aT : a ≤ T.card := Nat.div_le_self _ _
    have hi : T.card ≤ 2*M*a := by
      have h : T.card < T.card/M*M + M := Nat.lt_div_mul_add pm
      have h' : M ≤ M*a := Nat.le_mul_of_pos_right _ pa
      rw [mul_comm (T.card/M)] at h
      change T.card < M*a+M at h
      linarith
    let W := Bright c T a
    let R := T \ W
    have sw : W ⊆ T := fun _ h => (mem_sel.mp h).1
    have sr : R ⊆ T := sdiff_subset
    have half : 4*R.card ≤ T.card := (residual H.sym P diag thin budget sub hi big H.pos ab).trans lo
    obtain ⟨U,su,small,D,L,bd,short,old⟩ :=
      ih R (Finset.ssubset_iff_subset_ne.mpr ⟨sr,fun e => by have := congrArg Finset.card e; omega⟩) (sr.trans sub)
    let J := lists P T a
    have jj (x : V) (hx : x ∈ S) : (J x).card ≤ 2*M*q := short_lists P sub hx hi pa
    refine ⟨U,su.trans sr,small,fun x => J x ∪ D x,L+1,?_,?_,?_⟩
    · have aux : (L+1)^2 ≤ 2*L^2 + 2 := by
        have v := sq_nonneg ((L:ℤ)-1)
        exact_mod_cast (show ((L:ℤ)+1)^2 ≤ 2*L^2 + 2 by linarith)
      linarith only [Nat.mul_le_mul_right b aux,bd,half,ab.trans aT]
    · intro x hx
      apply (card_union_le _ _).trans
      change _ ≤ 2*M*q*(L+1)
      rw [mul_add,mul_one,add_comm (2*M*q*L)]
      exact Nat.add_le_add (jj x hx) (short x hx)
    let f (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∉ J x
    let s := A/a+1
    have ha : A ≤ a*s := by
      have e : A < A/a*a+a := Nat.lt_div_mul_add pa
      unfold s
      rw [mul_add,mul_comm a (A/a),mul_one]
      exact e.le
    have hsa : a*s ≤ 2*A := by
      have := aT.trans ((card_le_card sub).trans cap)
      unfold s
      rw [mul_add,mul_one]
      have := Nat.mul_div_le A a
      omega
    let D' := sel S (fun x => d x ≤ a ∧ a < count T (E x))
    have hd : D'.card ≤ t := thin T sub a ab hi
    have one (x : V) (hx : x ∈ S) : count W (f x) ≤ M*(q*s) +
        ((if x ∈ D' then K*b else 0) + (if a < d x then W.card else 0)) := by
      have any : count W (f x) ≤ K*b := by
        apply le_trans _ (clip x hx)
        apply card_le_card
        intro y hy
        obtain ⟨u,v,col,_⟩ := mem_sel.mp hy
        exact mem_nbr.mpr ⟨sub (sw u),v,col⟩
      have cols : count W (f x) ≤ W.card := card_le_card (show sel W (f x) ⊆ W from
        fun _ u => (mem_sel.mp u).1)
      by_cases high : a < d x
      · rw [if_pos high]; omega
      rw [if_neg high,add_zero]
      by_cases hy : x ∈ D'
      · rw [if_pos hy]; omega
      rw [if_neg hy,add_zero]
      have ok : count T (E x) ≤ a :=
        le_of_not_gt fun u => hy (mem_sel.mpr ⟨hx,le_of_not_gt high,u⟩)
      let Z := sel W (f x)
      have zw : Z ⊆ W := fun _ h => (mem_sel.mp h).1
      have zs : Z ⊆ S := zw.trans (sw.trans sub)
      have ex (v : V) (hv : v ∈ Z) : ∃ i, Star c T a v i := (mem_sel.mp (zw hv)).2
      let r (v : V) := if h : v ∈ Z then (ex v h).choose else c x x
      have big : ∀ v ∈ Z, Star c T a v (r v) := fun v hv => by
        simpa only [r,dif_pos hv] using (ex v hv).choose_spec
      have h := unlisted H P sub zs hx big pa ha ok (by
        intro v hv
        obtain ⟨_,xv,col,no⟩ := mem_sel.mp hv
        have nn := above_cap H (zs hv) sub (i := r v) (by
          have h' := big v hv; unfold Book.Star at h'; omega)
        exact ⟨xv,fun e => nn (e ▸ col),no⟩)
      apply Nat.le_of_mul_le_mul_left _ pa
      linarith only [h,Nat.mul_le_mul_right (q*s) hi,Nat.zero_le (Z.card*a)]
    have h := sum_le_sum one
    have ds : D' ⊆ S := fun _ h => (mem_sel.mp h).1
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_mem,inter_eq_right.mpr ds,
        sum_const,smul_eq_mul] at h
    have direct := h.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right (K*b) hd) _) _)
    have inc : 8*T.card*(S.card*(M*(q*s))) ≤ rate q*(A*S.card) := by
      calc
        _ ≤ 8*(2*M*a)*(S.card*(M*(q*s))) := by gcongr
        _ = 16*M^2*q*(a*s)*S.card := by ring
        _ ≤ 16*M^2*M*(2*A)*S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (by unfold M width; omega)) hsa)
        _ ≤ _ := by
          change _ ≤ 100*M^3*(A*S.card)
          linarith only [Nat.zero_le (M^3*A*S.card)]
    have hsub (x : V) : sel (T \ U) (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ J x ∪ D x) ⊆
        sel W (f x) ∪ sel (R \ U) (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x) := by
      intro y hy
      obtain ⟨u,ne,col,no⟩ := mem_sel.mp hy
      obtain ⟨ty,nu⟩ := mem_sdiff.mp u
      by_cases w : y ∈ W
      · exact mem_union_left _ (mem_sel.mpr ⟨w,ne,col,fun e => no (mem_union_left _ e)⟩)
      exact mem_union_right _ (mem_sel.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ty,w⟩,nu⟩,
        ne,col,fun e => no (mem_union_right _ e)⟩)
    have e := sum_le_sum (s := S) (fun x _ => (card_le_card (hsub x)).trans (card_union_le _ _))
    rw [sum_add_distrib] at e
    rw [Nat.succ_mul]
    apply le_trans _ (clip_potential _ _ _ _ _ _ _ H.pos half (ab.trans aT) old inc)
    apply Nat.mul_le_mul_left
    have move := credit_step S q d (show R.card+W.card = T.card from card_sdiff_add_card_eq_card sw) hi
    exact clip_add e direct (by omega)
private lemma clip_product {L : ℕ} (hb : 0 < b)
    (h : L^2*b ≤ 16*(width q*q)^2*n) (room : n^3 ≤ b^4) :
    n*L*(Nat.sqrt b+1) ≤ 8*(width q*q)*b^2 := by
  have f : 1 ≤ Nat.sqrt b := Nat.le_sqrt.mpr (by simpa using hb)
  have sq : (Nat.sqrt b+1)^2 ≤ 4*b := by
    have g := Nat.pow_le_pow_left (show Nat.sqrt b+1 ≤ 2*Nat.sqrt b by omega) 2
    linarith only [g,Nat.sqrt_le' b]
  apply (Nat.mul_self_le_mul_self_iff).mp
  calc
    _ = n^2*L^2*(Nat.sqrt b+1)^2 := by ring
    _ ≤ n^2*L^2*(4*b) := Nat.mul_le_mul_left _ sq
    _ = 4*n^2*(L^2*b) := by ring
    _ ≤ 4*n^2*(16*(width q*q)^2*n) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by linarith only [Nat.mul_le_mul_left (64*(width q*q)^2) room]

noncomputable def clippedFactor (q K : ℕ) : ℕ :=
  24*(width q*q) + 2*(width q*K + rate q + 2*K + 2*width q)

/-- Row allowances survive the improvement. The parameter r permits
scaling the exceptional-row threshold without rescaling the colour caps. -/
theorem clipped_profile (H : Caps c S B b A) (P : Outside c S q R)
    (diag : ∀ x, ¬ R x x) (thin : Control R S q b t d)
    (budget : ∑ x ∈ S, d x ≤ b^2) (big : t ≤ b)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (price : t^2*S.card ≤ r^2*b^3) (clip : ∀ x ∈ S, (nbr c S B x).card ≤ K*b) :
    mass c S B ≤ 24*(width q*q)*b^2 +
      2*(width q*K*b^2 + (rate q*b^2 + (2*r*K*b^2 + 2*width q*∑ x ∈ S, d x))) := by
  obtain ⟨U,su,small,D,L,bd,short,old⟩ := clipped_layers H P diag thin budget big cap clip (Subset.refl S)
  have listBound : (2*width q*q*L)^2*b ≤ 16*(width q*q)^2*S.card := by
    linarith only [Nat.mul_le_mul_left ((width q*q)^2) bd]
  have charge : L*(t*(K*b)) ≤ 2*r*K*b^2 := by
    have test : L*t ≤ 2*r*b := by
      apply Nat.mul_self_le_mul_self_iff.mp
      apply Nat.le_of_mul_le_mul_right _ H.pos
      linarith only [Nat.mul_le_mul_left (t^2) bd,price]
    linarith only [Nat.mul_le_mul_right (K*b) test]
  let R (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∈ D x ∧ c x y ∈ D y
  let bad (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x
  let Z (x y : V) := (x ∈ U ∧ y ∈ nbr c S B x) ∨ (y ∈ S \ U ∧ bad x y)
  have both' : (∑ x ∈ S, count S (R x)) ≤ 24*(width q*q)*b^2 := by
    apply le_trans (both (Subset.refl S) D H.small short (Nat.lt_succ_sqrt b).le)
    linarith only [clip_product H.pos listBound room]
  have loss : (∑ x ∈ S, count (S \ U) (bad x)) ≤ rate q*b^2 + (L*(t*(K*b)) + credit S q d S.card) := by
    rw [← Nat.sub_le_iff_le_add]
    have p := old
    apply Nat.le_of_mul_le_mul_left _ H.pos
    apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card+b by have := H.pos; omega)
    change b*(S.card+b)*((∑ x ∈ S, count (S \ U) (bad x)) - (L*(t*(K*b)) + credit S q d S.card)) ≤ _ at p
    linarith only [p,Nat.mul_le_mul_left (S.card*rate q) size,Nat.zero_le (rate q*b^4)]
  have endcost : (∑ x ∈ S, (if x ∈ U then (nbr c S B x).card else 0)) ≤
      width q*K*b^2 := by
    rw [sum_ite_mem,inter_eq_right.mpr su]
    apply (times U (K*b) (fun x hx => clip x (su hx))).trans
    linarith only [Nat.mul_le_mul_right (K*b) small]
  have paid : credit S q d S.card ≤ 2*width q*∑ x ∈ S, d x := by
    rw [credit,mul_sum]; exact sum_le_sum fun _ _ => min_le_right ..
  have zz : (∑ x ∈ S, count S (Z x)) ≤
      width q*K*b^2 + (rate q*b^2 + (2*r*K*b^2 + 2*width q*∑ x ∈ S, d x)) := by
    have step (x : V) : count S (Z x) ≤
        (if x ∈ U then (nbr c S B x).card else 0) + count (S \ U) (bad x) := by
      by_cases h : x ∈ U
      · rw [if_pos h]
        apply le_trans _ (card_union_le _ _)
        apply card_le_card
        intro y hy
        obtain ⟨_,u|v⟩ := mem_sel.mp hy
        · exact mem_union_left _ u.2
        · exact mem_union_right _ (mem_sel.mpr v)
      · rw [if_neg h,zero_add]
        exact card_le_card fun y hy => mem_sel.mpr
          ((mem_sel.mp hy).2.resolve_left (fun u => h u.1))
    apply le_trans (sum_le_sum (fun x _ => step x))
    rw [sum_add_distrib]
    exact Nat.add_le_add endcost (loss.trans (Nat.add_le_add_left (Nat.add_le_add charge paid) _))
  have step (x : V) (hx : x ∈ S) : (nbr c S B x).card ≤
      count S (R x) + (count S (Z x) + count S (fun y => Z y x)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    obtain ⟨sy,ne,col⟩ := mem_nbr.mp hy
    have col' : c y x ∈ B := (H.sym x y) ▸ col
    by_cases i : x ∈ U
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨sy,.inl ⟨i,hy⟩⟩))
    by_cases j : y ∈ U
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨sy,
        .inl ⟨j,mem_nbr.mpr ⟨hx,ne.symm,col'⟩⟩⟩))
    by_cases l : c x y ∈ D x
    · by_cases r' : c x y ∈ D y
      · exact mem_union_left _ (mem_sel.mpr ⟨sy,ne,col,l,r'⟩)
      rw [H.sym] at r'
      exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨sy,
        .inr ⟨mem_sdiff.mpr ⟨hx,i⟩,ne.symm,col',r'⟩⟩))
    exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨sy,
      .inr ⟨mem_sdiff.mpr ⟨sy,j⟩,ne,col,l⟩⟩))
  rw [mass_rows]
  apply le_trans (sum_le_sum step)
  rw [sum_add_distrib,sum_add_distrib,← swap_count S S Z]
  linarith only [both',zz,Nat.zero_le (b^2)]

theorem clipped_mass (H : Caps c S B b A) (P : Outside c S q R)
    (diag : ∀ x, ¬ R x x) (thin : Control R S q b t (fun _ => 0)) (big : t ≤ b)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (price : t^2*S.card ≤ b^3) (clip : ∀ x ∈ S, (nbr c S B x).card ≤ K*b) :
    mass c S B ≤ clippedFactor q K*b^2 := by
  have z := clipped_profile (r := 1) H P diag thin (by simp) big cap size room (by simpa using price) clip
  unfold clippedFactor
  simp only [sum_const_zero,mul_zero] at z
  linarith only [z,Nat.zero_le (width q*b^2)]

end Rainbow.Routes
