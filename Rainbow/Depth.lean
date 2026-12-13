import Rainbow.Sampling
import Rainbow.Forcing

/-! Common neighbourhoods for arbitrary choices from a growing set, and
the scale comparison needed to supply both sides with colour diversity. -/
noncomputable section
namespace Rainbow.Routes
open Finset Book Filter
open scoped Classical

noncomputable def multiplier (q p h : ℕ) := 2*(2*width q)^(6*(p+1))*(20*h^2)

noncomputable def cutoff (q p h : ℕ) :=
  2*(20*h^2)^(6*(p+1))*8192^(p+1)*(multiplier q p h*8192)^p + 1

private theorem penalty {q p h b s : ℕ}
    (fine : (s+1)^6 ≤ 8192*b^5) (large : cutoff q p h ≤ b) :
    2*((20*h^2*(s+1))^(6*(p+1))*(multiplier q p h*(s+1))^p) < b^(6*(p+1)) := by
  let M := multiplier q p h
  let d := 6*(p+1)
  let K := 2*(20*h^2)^d*8192^(p+1)*(M*8192)^p
  have less : K < b := large
  have bp : 1 ≤ b := by omega
  have one : s+1 ≤ 8192*b := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow]
    exact fine.trans (Nat.mul_le_mul (by norm_num) (pow_le_pow_right₀ bp (by decide)))
  have step : (s+1)^d ≤ (8192*b^5)^(p+1) := by
    unfold d
    rw [pow_mul]
    exact Nat.pow_le_pow_left fine _
  calc
    _ = 2*((20*h^2)^d*(s+1)^d*(M*(s+1))^p) := by rw [mul_pow (20*h^2)]
    _ ≤ 2*((20*h^2)^d*(8192*b^5)^(p+1)*(M*(8192*b))^p) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ step)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ one) _))
    _ = K*b^(5*(p+1)+p) := by
      rw [mul_pow 8192,← pow_mul,← mul_assoc M,mul_pow (M*8192),pow_add]
      unfold K
      ring
    _ < b*b^(5*(p+1)+p) := Nat.mul_lt_mul_of_pos_right less (by positivity)
    _ = _ := by rw [← pow_succ',show 5*(p+1)+p+1 = 6*(p+1) by omega]

/-- A violation at a single scale produces many rows. Every subsequent
choice of p of those rows has a large common pool of columns. -/
theorem deep_pool {V : Type*} {S : Finset V} {E : V → V → Prop} {q p h b s : ℕ}
    (hh : 3 ≤ h) (hs : 1 ≤ s) (fine : (s+1)^6 ≤ 8192*b^5)
    (large : cutoff q p h ≤ b)
    (fail : ¬ Control E S q b (multiplier q p h*(s+1)) (fun _ => 0)) :
    ∃ L ⊆ S, 20*h^2*(s+1) < L.card ∧ ∀ I ⊆ L, I.card = p →
      20*h^2*(s+1) < count S (fun y => ∀ x ∈ I, E x y) := by
  unfold Control at fail
  push_neg at fail
  obtain ⟨T,ts,a,ab,hi,many⟩ := fail
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq many.le
  have us : U ⊆ S := fun _ z => (mem_sel.mp (sub z)).1
  have deg (x : V) (hx : x ∈ U) : a ≤ count T (E x) :=
    (mem_sel.mp (sub hx)).2.2.le
  let d := 6*(p+1)
  let t := 20*h^2*(s+1)
  have pos : 0 < U.card := by rw [sz]; unfold multiplier width; positivity
  have main : 2*(T.card^d*t) ≤ a^d * U.card := by
    rw [sz]
    apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right t (Nat.pow_le_pow_left hi d))).trans
    rw [mul_pow]
    unfold multiplier t d
    ring_nf
    exact le_rfl
  have err : 2*(t^d*U.card^p) < a^d := by
    rw [sz]
    exact (penalty fine large).trans_le (Nat.pow_le_pow_left ab _)
  have test : T.card^d*t + U.card*(t^d*U.card^p) < a^d*U.card := by
    linarith only [main,Nat.mul_lt_mul_of_pos_left err pos]
  obtain ⟨L,lu,ll,good⟩ := sample_pool deg test
  refine ⟨L,lu.trans us,ll,fun I il eq => (good I il eq).trans_le ?_⟩
  exact card_le_card fun _ hx => mem_sel.mpr ⟨ts (mem_sel.mp hx).1,(mem_sel.mp hx).2⟩

private theorem scale_floor {k R : ℕ} (hp : 1 ≤ R) :
    let n := ⌊cubeScale k / (↑((16*R)^2 : ℕ) : ℝ)⌋₊
    n^3*(16*R)^6 ≤ k^4 := by
  let L := (16*R)^2
  let n := ⌊cubeScale k / L⌋₊
  have lp : 0 < (L : ℝ) := by unfold L; positivity
  have nonneg : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  have le : (n : ℝ)*L ≤ cubeScale k :=
    (le_div_iff₀ lp).mp (Nat.floor_le (div_nonneg nonneg lp.le))
  have cube := pow_le_pow_left₀ (by positivity) le 3
  rw [mul_pow,cubeScale_pow] at cube
  change n^3*(16*R)^6 ≤ k^4
  rw [show (16*R)^6 = L^3 by unfold L; ring]
  exact_mod_cast cube

private theorem scale_room {k R n b A : ℕ} (hp : 1 ≤ R) (hk : 1 ≤ k)
    (ratio : k ≤ 8*R*b) (cube : n^3*(16*R)^6 ≤ k^4) (cap : A*k ≤ 2*n^2) :
    9*R*A*n ≤ b^3 := by
  have cost : 18*R*(8*R)^3 ≤ (16*R)^6 := by
    have le : R^4 ≤ R^6 := pow_le_pow_right₀ hp (by decide)
    linarith only [le,Nat.zero_le (R^4)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k*(16*R)^6 by positivity)
  calc
    _ = (A*k)*(9*R*n*(16*R)^6) := by ring
    _ ≤ (2*n^2)*(9*R*n*(16*R)^6) := Nat.mul_le_mul_right _ cap
    _ = 18*R*(n^3*(16*R)^6) := by ring
    _ ≤ 18*R*k^4 := Nat.mul_le_mul_left _ cube
    _ = 18*R*k^3*k := by ring
    _ ≤ 18*R*(8*R*b)^3*k := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ratio _))
    _ = (18*R*(8*R)^3)*(b^3*k) := by ring
    _ ≤ (16*R)^6*(b^3*k) := Nat.mul_le_mul_right _ cost
    _ = _ := by ring

private theorem scale_fine {k n b A s : ℕ} (hb : 1 ≤ b) (bk : b ≤ k)
    (room : n^3 ≤ b^4) (cap : A*k ≤ 2*n^2) (sqbd : (s+1)^2 ≤ 9*A) :
    (s+1)^6 ≤ 8192*b^5 := by
  have cube : A^3 ≤ 8*b^5 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^3 by positivity)
    calc
      _ = (A*b)^3 := by rw [mul_pow]
      _ ≤ (2*n^2)^3 := Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ bk).trans cap) _
      _ = 8*(n^3)^2 := by ring
      _ ≤ 8*(b^4)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _)
      _ = _ := by ring
  calc
    _ = ((s+1)^2)^3 := by ring
    _ ≤ (9*A)^3 := Nat.pow_le_pow_left sqbd _
    _ ≤ _ := by linarith only [cube,Nat.zero_le (b^5)]

/-- Keep the slack from the floor when paying for two sets of square-root size. -/
theorem deep_scale (m r R : ℕ) (hp : 1 ≤ R) (hm : m^2 ≤ R) :
    ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / (↑((16*R)^2 : ℕ) : ℝ)⌋₊
    ∃ (b A s : ℕ) (w : Fin k → ℕ) (B : Finset (Fin k)),
      1 ≤ n ∧ (∑ i, w i) = n.choose 2 ∧ 1 ≤ b ∧ A ≤ b^2 ∧
      (∀ i, w i ≤ A) ∧ (∀ i ∈ B, w i ≤ b) ∧
      A*n ≤ b^3 ∧ n ≤ A ∧ n^3 ≤ b^4 ∧ r ≤ b ∧ R*b^2 < ∑ i ∈ B, w i ∧
      1 ≤ s ∧ A ≤ s*s ∧ (s+1)^6 ≤ 8192*b^5 ∧ m*(s+1) ≤ b ∧ (m*(s+1))^2*n ≤ b^3 := by
  filter_upwards [scale_budget (r+8) R hp,eventually_ge_atTop 1] with k h hk
  let n := ⌊cubeScale k / (↑((16*R)^2 : ℕ) : ℝ)⌋₊
  obtain ⟨hn,b,A,w,B,ws,bp,ba,wa,wb,size,cap,room,big,rel,eq,large⟩ := h
  have bk : b ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ bp
    calc
      _ = b^2 := by ring
      _ ≤ R*b^2 := Nat.le_mul_of_pos_left _ hp
      _ ≤ ∑ i ∈ B, w i := large.le
      _ ≤ B.card*b := times B _ wb
      _ ≤ k*b := Nat.mul_le_mul_right _ (by simpa using card_le_univ B)
  have total : R*b^2 ≤ n^2 := by
    apply large.le.trans
    apply (sum_le_sum_of_subset (subset_univ B)).trans
    rw [ws]
    exact Nat.choose_le_pow ..
  have bn : b ≤ n := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    exact (Nat.le_mul_of_pos_left _ hp).trans total
  have kn : k ≤ n^2 := by
    apply rel.trans
    apply le_trans _ total
    rw [sq]
    calc
      _ ≤ b*R*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right R (by omega))
      _ = _ := by ring
  have ak : A*k ≤ 2*n^2 := by
    change A = n^2/k+1 at eq
    rw [eq,Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (n^2) k
    omega
  let s := Nat.sqrt A + 1
  have ap : 1 ≤ A := hn.trans cap
  have pos : 1 ≤ Nat.sqrt A := Nat.le_sqrt.mpr (by simpa using ap)
  have sqbd : (s+1)^2 ≤ 9*A := by
    have le : s+1 ≤ 3*Nat.sqrt A := by unfold s; omega
    apply (Nat.pow_le_pow_left le 2).trans
    linarith only [Nat.sqrt_le' A]
  have paid : (m*(s+1))^2*n ≤ b^3 := by
    rw [mul_pow]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul hm sqbd)).trans
    rw [show R*(9*A)*n = 9*R*A*n by ring]
    exact scale_room hp hk rel (scale_floor hp) ak
  have fit : m*(s+1) ≤ b := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    apply Nat.le_of_mul_le_mul_right _ bp
    exact (Nat.mul_le_mul_left _ bn).trans (paid.trans_eq (pow_succ _ _))
  exact ⟨b,A,s,w,B,hn,ws,bp,ba,wa,wb,size,cap,room,by omega,large,
    by unfold s; omega,(Nat.lt_succ_sqrt A).le,scale_fine bp bk room ak sqbd,fit,paid⟩

end Rainbow.Routes
