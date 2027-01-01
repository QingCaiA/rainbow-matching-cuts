import Rainbow.ReadyStock
import Rainbow.Interpolation
import Rainbow.BookB2

open Finset Filter
noncomputable section
namespace Rainbow.Diamond
open ChainRate Damage
variable {k n m r s : ℕ}

theorem repeated_stock (m s : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, 2*k ≤ ⌊rate k/L⌋₊ ∧
      ∀ n, 2*k ≤ n → n ≤ ⌊rate k/L⌋₊ → Overlay.Stock (many Target m) k n s s := by
  let v := Fintype.card (W ⊕ E)
  obtain ⟨L,hl,stock⟩ := robust_interval (s+(m-1)*v+(m-1)*v^2)
  refine ⟨L,hl,?_⟩
  filter_upwards [stock] with k z
  refine ⟨z.1,?_⟩
  intro n lo hi
  obtain ⟨w,ws,all⟩ := z.2 n lo hi
  refine ⟨w,ws,?_⟩
  intro c hc U F hu hf
  apply packB
  intro X Y hx hy
  exact all c hc _ _ ((card_union_le ..).trans ((Nat.add_le_add hu hx).trans
    (Nat.le_add_right ..))) ((card_union_le ..).trans ((Nat.add_le_add hf hy).trans
      (Nat.add_le_add_right (Nat.le_add_right ..) _)))

theorem repeated_top (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {i | Graph.Universal univ (many Target m) k i} N ∧ (N:ℝ) ≤ 131*rate k := by
  classical
  filter_upwards [upper] with k h
  obtain ⟨N,u,sm⟩ := h
  have up := avoid_many hm u.1
  have ex : ∃ M, Graph.Universal univ (many Target m) k M := ⟨_,up⟩
  exact ⟨Nat.find ex,Nat.isLeast_find ex,(Nat.cast_le.mpr (Nat.find_min' ex up)).trans sm⟩

theorem plain (m : ℕ) (hm : 1 ≤ m) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      Overlay.Failure (many Target m) k ⌊rate k/L⌋₊ ∧
      ∃ N : ℕ, IsLeast {i | Graph.Universal univ (many Target m) k i} N ∧
        rate k / L < N ∧ (N:ℝ) ≤ 131*rate k := by
  obtain ⟨L,hl,st⟩ := repeated_stock m 0
  refine ⟨L,hl,?_⟩
  filter_upwards [st,repeated_top m hm,regular] with k stock top reg
  obtain ⟨N,up,cap⟩ := top
  obtain ⟨w,ws,hit⟩ := stock.2 _ stock.1 le_rfl
  have bad : Overlay.Failure (many Target m) k ⌊rate k/L⌋₊ :=
    ⟨w,ws,any_budget reg.pos w ws,fun c hc => Rainbow.Link.copy (hit _ hc ∅ ∅ (by simp) (by simp))⟩
  obtain ⟨M,least,low,u⟩ := Overlay.finish bad up.1
  exact ⟨bad,M,least,Nat.lt_of_floor_lt low,(Nat.cast_le.mpr u).trans cap⟩

open scoped Classical in
theorem first_regular : Interpolate.Regular Target := by
  obtain ⟨L,lp,st⟩ := robust_interval 0
  let g (p : ℕ) := sInf {n | Graph.Universal univ Target p n}
  have both : ∀ᶠ p : ℕ in atTop, Interpolate.Least Target p (g p) ∧
      rate p / L < g p ∧ (g p:ℝ) ≤ 131*rate p ∧ Regular p := by
    filter_upwards [st,upper,regular] with k stock top reg
    obtain ⟨N,up,cap⟩ := top
    have e : g k = N := up.csInf_eq
    rw [e]
    obtain ⟨w,ws,hit⟩ := stock.2 _ stock.1 le_rfl
    have bad : Overlay.Failure Target k ⌊rate k/L⌋₊ :=
      ⟨w,ws,any_budget reg.pos w ws,fun c hc => Rainbow.Link.copy (hit _ hc ∅ ∅ (by simp) (by simp))⟩
    obtain ⟨M,least,low,u⟩ := Overlay.finish bad up.1
    have z : M = N := least.unique up
    subst M
    exact ⟨up,Nat.lt_of_floor_lt low,cap,reg⟩
  obtain ⟨i,ev⟩ := eventually_atTop.mp both
  let D := 786*L
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨g,D,by unfold D;omega,?_⟩
  filter_upwards [eventually_ge_atTop i,logs.eventually
    (eventually_ge_atTop ((2*(D:ℝ)+1)*L))] with p pi lg
  obtain ⟨u,low,_,reg⟩ := ev p pi
  have l := (div_lt_iff₀ (Nat.cast_pos.mpr lp)).mp low
  refine ⟨u,?_,?_⟩
  · have x : (2*(D:ℝ)+1)*p ≤ g p := by
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr lp : (0:ℝ) < L)
      unfold rate at l
      linarith only [l,mul_le_mul_of_nonneg_left (lg.trans reg.upper) (Nat.cast_nonneg p)]
    exact_mod_cast x
  intro k pk kp
  obtain ⟨_,_,h,r⟩ := ev k (pi.trans pk)
  have y : (g k:ℝ) ≤ D*g p := by
    unfold D
    push_cast
    linarith only [h,Dual.half r reg pk kp,l]
  exact_mod_cast y

theorem calibration : Interpolate.Law Target (Book.adj 3) := by
  obtain ⟨_,_,strip⟩ := Bridge.of_grid (Book.bookGrid 3)
  exact Interpolate.law first_regular strip (Book.bookCycle (by decide))
    (gridMiddle (Book.bookGrid 3) (fun _ => Book.bookTop (by decide)))

end Rainbow.Diamond

open Finset Filter
namespace Rainbow.SubBooks
open ChainRate Damage Dual Diamond
variable {k n r t m : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
  {G : X → X → Prop} {H : Y → Y → Prop}

/-- One fine histogram. The second guarantee works for arbitrary point and
colour sets chosen after the colouring and after the first embedding. -/
def Together (G : X → X → Prop) (H : Y → Y → Prop) (k n : ℕ) :=
  ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c →
      Graph.Copy c univ G ∧ Overlay.Fresh c H (Fintype.card X) ((Fintype.card X)^2) ∧
      Graph.Copy c univ (Overlay.union G H)

theorem together_of_joint
    (h : Overlay.Joint G H k n 0 0 (Fintype.card X) ((Fintype.card X)^2)) :
    Together G H k n := by
  obtain ⟨w,ws,ex,hit⟩ := h
  refine ⟨w,ws,ex,?_⟩
  intro c hc
  obtain ⟨l,z⟩ := hit c hc
  have g := l ∅ ∅ (by simp) (by simp)
  refine ⟨Rainbow.Link.copy g,z,?_⟩
  obtain ⟨f,i,_,d,_⟩ := g
  let U := univ.image f
  let F := univ.image fun e : X × X => c (f e.1) (f e.2)
  exact Overlay.splice i (fun x => mem_image_of_mem f (mem_univ x)) d
    (z U F (card_image_le.trans (by simp)) (card_image_le.trans (by simp [sq])))
    (fun x y _ => mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)

theorem Together.bad (h : Together G H k n) : Overlay.Failure (Overlay.union G H) k n := by
  obtain ⟨w,ws,ex,hit⟩ := h
  exact ⟨w,ws,ex,fun c hc => (hit c hc).2.2⟩

theorem generic_lower (t : ℕ) (supply :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, 2*k ≤ ⌊rate k/L⌋₊ ∧
      ∀ n, 2*k ≤ n → n ≤ ⌊rate k/L⌋₊ → Overlay.Stock G k n 0 0) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r*(2*J)^2 ≤ k →
      let n := ⌊window k r / J⌋₊
      2*k ≤ n ∧ Together G (many (Book.adj t) r) k n := by
  obtain ⟨L,lp,stock⟩ := supply
  obtain ⟨D,_,strip⟩ := Bridge.of_grid (Book.bookGrid t)
  let a := Fintype.card X
  let b := Fintype.card (Book.Node t)
  let J := 6*L + Bridge.cost D a b
  have jp : 0 < J := by unfold J;omega
  have tend : Tendsto (fun k : ℕ => k/2) atTop atTop := by
    apply tendsto_atTop.2
    intro u
    filter_upwards [eventually_ge_atTop (2*u)] with k h
    omega
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨J,jp,?_⟩
  filter_upwards [regular,tend.eventually regular,tend.eventually stock,tend.eventually strip,
    logs.eventually (eventually_ge_atTop (2*(J:ℝ))),eventually_ge_atTop ((2*J)^3)]
    with k reg small st book lg width
  intro r rp few
  let n := ⌊window k r / J⌋₊
  have kp := small.pos
  obtain ⟨lo,hi,paid⟩ := room reg jp (lg.trans reg.upper) width rp few
  have hiD := use_half (r:=r) reg small lp (show 6*L ≤ J from Nat.le_add_right ..)
  have left := st.2 n (by unfold n;omega) hiD
  obtain ⟨cap,space,cut⟩ := Bridge.pay (show Bridge.cost D a b ≤ J from Nat.le_add_left ..)
    rp (le_refl _) kp lo hi paid
  rw [one_mul] at space cut
  have nk : 2*(k/2) ≤ n := by unfold n;omega
  have wt := book n nk cap
  have right : Overlay.Stock (many (Book.adj t) r) (k/2) n a (a^2) := by
    obtain ⟨w,ws,_,hit⟩ := held wt kp (by omega) space cut
    exact ⟨w,ws,fun c hc => hit c hc r _ le_rfl⟩
  exact ⟨lo,together_of_joint (Overlay.twin kp kp (by omega) left right)⟩

theorem generic_upper (ceiling : Crown.LogUpper G) (ht : 1 ≤ t) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ k → ∃ N : ℕ,
      Graph.Universal univ (Overlay.union G (many (Book.adj t) r)) k N ∧
      (N:ℝ) ≤ 131*window k r := by
  filter_upwards [regular,ceiling] with k reg ceiling
  intro r rp rk
  let s := Real.sqrt ((k:ℝ)^3/r)
  by_cases cut : rate k ≤ s
  · obtain ⟨M,least,cap⟩ := ceiling
    exact ⟨M,Overlay.left_tail _ least.1,by unfold window;rw [min_eq_left cut];exact cap⟩
  have two : 2 ≤ r := by
    by_contra! bad
    have one : r = 1 := by omega
    subst r
    exact cut (min_eq_left_iff.mp (one_book reg))
  have pos : 1 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rw [one_pow,one_le_div (Nat.cast_pos.mpr rp)]
    exact_mod_cast rk.trans (Nat.le_self_pow (by decide : 3 ≠ 0) k)
  refine ⟨_,Overlay.right_tail _ (many_sqrt (Book.bookCycle ht) two rk),?_⟩
  unfold window
  rw [min_eq_right (le_of_not_ge cut),Nat.cast_add,Nat.cast_one]
  change (⌈2*s⌉₊:ℝ)+1 ≤ 131*s
  linarith only [pos,Nat.ceil_lt_add_one (show 0 ≤ 2*s by linarith)]

/-- Any fixed positive multiplicity m. The number of books ranges over
a sufficiently small linear interval, with constants independent of r. -/
theorem law (m t : ℕ) (hm : 1 ≤ m) (ht : 1 ≤ t) :
    ∃ J K : ℕ, 0 < J ∧ (2*J)^2 ≤ K ∧ ∀ k ≥ K, ∀ r : ℕ, 1 ≤ r → r*(2*J)^2 ≤ k →
      let n := ⌊window k r / J⌋₊
      2*k ≤ n ∧ Together (many Target m) (many (Book.adj t) r) k n ∧
      ∃ N : ℕ, IsLeast {i | Graph.Universal univ (Bridge.sumGraph Target (Book.adj t) m r) k i} N ∧
        n < N ∧ window k r / J < N ∧ (N:ℝ) ≤ 131*window k r := by
  obtain ⟨J,jp,w⟩ := generic_lower t (repeated_stock m 0)
  obtain ⟨K,base⟩ := eventually_atTop.1 (w.and (generic_upper (G := many Target m) (repeated_top m hm) ht))
  refine ⟨J,max K ((2*J)^2),jp,le_max_right ..,?_⟩
  intro k hk r rp few
  obtain ⟨l,u⟩ := base k ((le_max_left ..).trans hk)
  obtain ⟨wide,hit⟩ := l r rp few
  obtain ⟨M,tail,cap⟩ := u r rp ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (2*J)^2)).trans few)
  obtain ⟨N,least,fail,ub⟩ := Overlay.finish hit.bad tail
  refine ⟨wide,hit,N,least,fail,?_,(Nat.cast_le.mpr ub).trans cap⟩
  exact (Nat.lt_of_floor_lt fail)

end Rainbow.SubBooks
