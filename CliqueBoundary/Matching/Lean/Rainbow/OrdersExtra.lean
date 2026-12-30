import Rainbow.Survive
import Rainbow.Orders

/-! A single distribution works before host edges, vertices and colours are forbidden. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {W E V C : Type*} [Fintype W] [Fintype E] {a b : E → W}
    {c : V → V → C} {K J : Finset W} {D : Finset E} {S P : Finset V} {F B : Finset C}
    {q h s m A : ℕ}

open Filter

def Persistent (a b : E → W) :=
  ∀ j : ℕ, ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / L⌋₊
    ∃ (A : ℕ) (w : Fin k → ℕ), n ≤ A ∧ (∀ i, w i ≤ A) ∧
      (∑ i, w i) = n.choose 2 ∧ (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (P : Finset (Fin n)) (F : Finset (Fin k)), P.card ≤ j → F.card ≤ j →
      ∀ Z : Fin n → Fin n → Prop, (∀ x y, Z x y ↔ Z y x) → volume univ Z ≤ 2*A →
        Surviving c a b Z P F

theorem persistent (ne : ∀ i, a i ≠ b i) (cut : Almost a b K D)
    (split : ∃ J : Finset W, Wood a b (internal a b J) ∧ Wood a b (internal a b Jᶜ)) :
    Persistent a b := by
  intro j
  let u := Fintype.card W + Fintype.card E
  let h := Fintype.card W + 5*Fintype.card E + j + 4
  let q := Fintype.card W + 3*Fintype.card E + j + j + 1
  let M := multiplier q u h
  let R := toll q h K.card j + M^2 + 1
  have rp : 1 ≤ R := by unfold R; omega
  have mp : M^2 ≤ R := by unfold R; omega
  refine ⟨(16*R)^2,pow_pos (Nat.mul_pos (by decide) rp) _,?_⟩
  filter_upwards [deep_scale M (cutoff q u h) R rp mp,eventually_ge_atTop 1] with k hk pos
  obtain ⟨m,A,s,w,B,_,ws,bp,sq,wa,wb,size,cap,space,large,ex,hs,bd,fine,few,price⟩ := hk
  refine ⟨A,w,cap,wa,ws,any_budget pos w ws,?_⟩
  intro c hc P F hp hf Z sym loss
  have H : Caps c univ B m A :=
    ⟨hc.1,bp,sq,fun i => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  apply resilient_forest H ne cut split (by unfold h; omega : _ ≤ h)
    (by unfold q; omega : _ ≤ q) (by simpa using cap) (by simpa using size)
    (by simpa using space) hs bd fine (rfl : u = _) large few (by simpa using price)
    _ sym loss
  have e : toll q h K.card P.card ≤ R := by
    have w' : toll q h K.card P.card ≤ toll q h K.card j := by unfold toll; omega
    exact w'.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  rw [mass_sum]
  have z : ∑ i ∈ B, mass c univ {i} = 2 * ∑ i ∈ B, w i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => hc.2 i
  rw [z]
  exact (Nat.mul_le_mul_right _ e).trans_lt (ex.trans_le (by omega))

theorem simple_persistent (ne : ∀ i, a i ≠ b i) (cut : Almost a b K D)
    (simple : ∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j) :
    Persistent a b := persistent ne cut (cut.change ne simple)

/-- No assumption that the target has a finite threshold. -/
def LowerScale {X : Type*} [Fintype X] (G : X → X → Prop) :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
    Graph.Universal univ G k N → cubeScale k / L < (N : ℝ)

theorem Persistent.lower (pass : Persistent a b) : LowerScale (Adj a b) := by
  obtain ⟨L,lp,low⟩ := pass 0
  refine ⟨L,lp,?_⟩
  filter_upwards [low] with k hk
  intro N univN
  have pos : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  apply (Nat.floor_lt (by positivity)).mp
  by_contra! le
  obtain ⟨A,w,_,_,ws,_,hit⟩ := hk
  obtain ⟨c,sc,m,nc⟩ := univN _ le w ws
  obtain ⟨f,g,inj,done,_⟩ := hit c ⟨sc,m⟩ ∅ ∅ (by simp) (by simp) (fun _ _ => False)
    (fun _ _ => Iff.rfl) (by simp [volume,count,sel])
  exact nc (realize_copy sc inj done)

theorem Persistent.middle (pass : Persistent a b) (ne : ∀ i, a i ≠ b i)
    {U : Finset W} (pos : U.Nonempty) (I : Finset E)
    (inside : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U) (busy : 2*U.card ≤ I.card) :
    Middle (Adj a b) := by
  have paths := subdivided_paths ne
  have no : ¬ Slots (Sum.inl ∘ a : E → W ⊕ E) (Sum.inl ∘ b) := by
    intro sl
    let f : W → W ⊕ E := Sum.inl
    have bd := capacity sl (fun i eq => ne i (Sum.inl.inj eq)) (pos.image f) I
      (fun i hi => ⟨mem_image_of_mem f (inside i hi).1,mem_image_of_mem f (inside i hi).2⟩)
    rw [card_image_of_injective _ (show Function.Injective f from fun _ _ e => Sum.inl.inj e)] at bd
    omega
  obtain ⟨L,lp,low⟩ := pass.lower
  refine ⟨L,lp,?_⟩
  filter_upwards [low,eventually_ge_atTop 1] with k hk kp
  have up := obstruction paths no kp
  have ex : ∃ N, Graph.Universal univ (Adj a b) k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,hk _ (Nat.find_spec ex),?_⟩
  have big : 1 ≤ cubeScale k := Real.one_le_rpow (by exact_mod_cast kp) (by norm_num)
  have hn : (Nat.find ex:ℝ) ≤ ↑⌈12288*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12288*cubeScale k)
  linarith only [hn,h',big]

end Rainbow.Routes
