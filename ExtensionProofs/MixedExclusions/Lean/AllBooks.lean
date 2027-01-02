import Transfer

/- Interpolation with arbitrary nonzero page count.
   The only hypothesis on the first graph in all_pages is Bounds.
   No interval of failures for that graph, or middle-scale upper
   bound for a single book, is needed. -/
namespace Rainbow.AllBooks
open Finset Filter Damage ChainRate Dual Transfer942
variable {X Y : Type*} [Fintype X] [Fintype Y]
  {G : X → X → Prop} {H : Y → Y → Prop} {k n t : ℕ}

/-- Each prescribed first embedding is literally the restriction of
    a full embedding. The very same table and colouring are used. -/
def Keeps (G : X → X → Prop) (H : Y → Y → Prop) (k n : ℕ) :=
  ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c →
      Graph.Copy c univ G ∧
      ∀ f : X → Fin n, Function.Injective f → Link.Unique c G f →
        ∃ g : X ⊕ Y → Fin n, Function.Injective g ∧
          Link.Unique c (Overlay.union G H) g ∧ ∀ x, g (.inl x) = f x

theorem keep (h : SubBooks.Together G H k n) : Keeps G H k n := by
  obtain ⟨w,ws,ex,s⟩ := h
  refine ⟨w,ws,ex,?_⟩
  intro c hc
  obtain ⟨copy,z,_⟩ := s c hc
  refine ⟨copy,?_⟩
  intro f i d
  let U := univ.image f
  let F := univ.image fun e : X × X => c (f e.1) (f e.2)
  obtain ⟨a,j,p,e,r⟩ := z U F (card_image_le.trans (by simp))
    (card_image_le.trans (by simp [sq]))
  have apart (x y) : f x ≠ a y := fun l => (mem_sdiff.mp (p y)).2
    (l ▸ mem_image_of_mem f (mem_univ x))
  have cover (x y) : c (f x) (f y) ∈ F := mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
  refine ⟨Sum.elim f a,?_,?_,fun _ => rfl⟩
  · rintro (x|x) (y|y) l
    · exact congrArg Sum.inl (i l)
    · exact (apart _ _ l).elim
    · exact (apart _ _ l.symm).elim
    exact congrArg Sum.inr (j l)
  rintro (x|x) (y|y) xy (u|u) (v|v) uv l <;>
    simp only [Overlay.union,Sum.elim] at xy uv l <;> try contradiction
  · rcases d x y xy u v uv l with q|q
    · exact .inl ⟨congrArg Sum.inl q.1,congrArg Sum.inl q.2⟩
    exact .inr ⟨congrArg Sum.inl q.1,congrArg Sum.inl q.2⟩
  · exact (r u v uv (l ▸ cover x y)).elim
  · exact (r x y xy (l.symm ▸ cover u v)).elim
  rcases e x y xy u v uv l with q|q
  · exact .inl ⟨congrArg Sum.inr q.1,congrArg Sum.inr q.2⟩
  exact .inr ⟨congrArg Sum.inr q.1,congrArg Sum.inr q.2⟩

def Claim (G : X → X → Prop) (t : ℕ) :=
  ∃ J K : ℕ, 0 < J ∧ (2*J)^2 ≤ K ∧ ∀ k ≥ K, ∀ r : ℕ, 1 ≤ r → r*(2*J)^2 ≤ k →
    let T := min (((k:ℝ)^4 / Real.log k)^((1:ℝ)/3)) (Real.sqrt ((k:ℝ)^3/r))
    ∃ n N : ℕ, 2*k ≤ n ∧ Keeps G (many (Book.adj t) r) k n ∧
      IsLeast {s | Graph.Universal univ (Overlay.union G (many (Book.adj t) r)) k s} N ∧
      T/J < (n:ℝ)+1 ∧ n < N ∧ (N:ℝ) ≤ 131*T

theorem all_pages (ht : 1 ≤ t) (b : Bounds G) : Claim G t := by
  classical
  obtain ⟨g,D,dp,reg⟩ := regular_of_bounds b
  obtain ⟨L,lp,bound⟩ := b
  have upper : Crown.LogUpper G := by
    filter_upwards [bound] with k h
    obtain ⟨N,z,_,w⟩ := h
    exact ⟨N,z,w⟩
  obtain ⟨l,base⟩ := eventually_atTop.1 (reg.and (eventually_ge_atTop 1))
  have lpos := (base l le_rfl).2
  obtain ⟨A,_,strip⟩ := Bridge.of_grid (Book.bookGrid t)
  let J := L + Bridge.cost A (Fintype.card X) (Fintype.card (Book.Node t))
  have jp : 0 < J := by unfold J; omega
  let P := D*J
  have pp : 0 < P := Nat.mul_pos dp jp
  have jle : J ≤ P := Nat.le_mul_of_pos_left _ dp
  have tend : Tendsto (fun k : ℕ => k/2) atTop atTop := by
    apply tendsto_atTop.2
    intro i
    filter_upwards [eventually_ge_atTop (2*i)] with k h
    omega
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,ev⟩ := eventually_atTop.1 ((tend.eventually strip).and
    (regular.and ((logs.eventually (eventually_ge_atTop (2*(P:ℝ)))).and
    (bound.and (SubBooks.generic_upper upper ht)))))
  refine ⟨P,K+2*l+g l+(2*P)^3+(2*P)^2,pp,by omega,?_⟩
  intro k hk r rp fit
  obtain ⟨w,kr,lg,⟨M,ms,ml,_⟩,top⟩ := ev k (by omega)
  have kpos : 1 ≤ k/2 := by omega
  have lq : l ≤ k/2 := by omega
  have hm : M = g k := IsLeast.unique ms (base k (by omega)).1.1
  subst M
  let n := ⌊window k r/J⌋₊
  have jle' : 2*(J:ℝ) ≤ 2*(P:ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 jle
  have small : r*(2*J)^2 ≤ k :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 jle) 2)).trans fit
  have wide : (2*J)^3 ≤ k :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 jle) 3).trans (by omega)
  obtain ⟨lo,hi,paid⟩ := room kr jp (jle'.trans (lg.trans kr.upper)) wide rp small
  change 2*k ≤ n at lo
  have strong : D*(2*k) ≤ n := by
    have low := (room kr pp (lg.trans kr.upper) (by omega : (2*P)^3 ≤ k) rp fit).1
    have pos : (0:ℝ) < P := Nat.cast_pos.mpr pp
    have nz : 0 ≤ window k r := le_min (zero_le_one.trans kr.one) (Real.sqrt_nonneg _)
    have z := (le_div_iff₀ pos).mp ((Nat.cast_le.mpr low).trans
      (Nat.floor_le (div_nonneg nz pos.le)))
    apply Nat.le_floor
    rw [le_div_iff₀ (Nat.cast_pos.mpr jp : (0:ℝ) < J)]
    simpa only [Nat.cast_mul,P,mul_assoc,mul_left_comm,mul_comm] using z
  have bigger : n < g k := by
    have u : window k r / J < g k := by
      apply lt_of_le_of_lt _ ml
      exact div_le_div₀ (zero_le_one.trans kr.one) (min_le_left ..)
        (Nat.cast_pos.mpr lp) (Nat.cast_le.mpr (Nat.le_add_right ..))
    exact (Nat.floor_lt (div_nonneg (le_min (zero_le_one.trans kr.one)
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg J))).mpr u
  obtain ⟨p,pl,pq,x,y⟩ := Interpolate.cross (D:=D) (n:=n) g lpos lq (by omega)
    (fun i h => (base i h).1.2.2) (by omega : k/2 ≤ k) (by omega)
  rw [min_eq_right bigger] at y
  have m : 2*k < g p := lt_of_mul_lt_mul_left (lt_of_lt_of_le
    (show D*(2*k) < n+1 by omega) y) (Nat.zero_le _)
  have z : g p - 1 ≤ n := by omega
  obtain ⟨room',area,cut⟩ := Bridge.pay
    (show Bridge.cost A (Fintype.card X) (Fintype.card (Book.Node t)) ≤ J from Nat.le_add_left ..)
    rp (le_refl r) kpos lo hi paid
  have win := w (g p - 1) (by omega)
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left z 3)).trans room')
  rw [one_mul] at area cut
  have hit := extend_at_failure (k:=k) (by omega : 1 ≤ p) kpos (by omega)
    (by omega) (base p pl).1.1 win (by omega)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left z 2)).trans area)
    ((Nat.mul_le_mul_left _ z).trans cut)
  have rk : r ≤ k := (Nat.le_mul_of_pos_right r (by positivity : 0 < (2*P)^2)).trans fit
  obtain ⟨_,tail,cap⟩ := top r rp rk
  obtain ⟨N,least,fail,ub⟩ := Overlay.finish hit.bad tail
  dsimp only
  rw [← formula kr]
  refine ⟨g p-1,N,by omega,keep hit,least,?_,fail,(Nat.cast_le.mpr ub).trans cap⟩
  change window k r / P < (↑(g p-1):ℝ)+1
  rw [← Nat.cast_succ,show (g p-1).succ = g p by omega]
  rw [div_lt_iff₀ (Nat.cast_pos.mpr pp : (0:ℝ) < P)]
  have a : window k r < ↑(n+1)* (J:ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (div_lt_iff₀ (Nat.cast_pos.mpr jp)).mp (Nat.lt_floor_add_one _)
  apply a.trans_le
  simpa only [P,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr y) (Nat.cast_nonneg J : (0:ℝ) ≤ J)

theorem subdivision {m : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) :
    Claim (many Diamond.Target m) t := by
  apply all_pages ht
  obtain ⟨L,lp,lo⟩ := Diamond.plain m hm
  refine ⟨L,lp,?_⟩
  filter_upwards [lo] with k h
  exact h.2

#print axioms keep
#print axioms all_pages
#print axioms subdivision
end Rainbow.AllBooks
