import Rainbow.Clipped
import Rainbow.Depth

/-! A dichotomy for an arbitrary exceptional relation. -/
noncomputable section
namespace Rainbow.Routes
open Finset Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {c : V → V → C} {S : Finset V} {B : Finset C} {b A q p u h s L : ℕ}
  {R : V → V → Prop}

/-- In the first outcome the spare centre is not among the p rows. -/
def Hub (c : V → V → C) (S : Finset V) (B : Finset C) (R : V → V → Prop)
    (p t : ℕ) :=
  ∃ z ∈ S, ∃ I ⊆ S, I.card = p ∧ z ∉ I ∧ ∃ T ⊆ nbr c S B z,
    t < T.card ∧ ∀ x ∈ I, ∀ y ∈ T, R x y

def Full (R : V → V → Prop) (S : Finset V) (u t : ℕ) :=
  ∃ U ⊆ S, t < U.card ∧ ∀ I ⊆ U, I.card = u →
    t < count S (fun y => ∀ x ∈ I, R x y)

theorem hub_of_many (H : Caps c S B b A) (P : Outside c S q R)
    (many : 2*p < count S (fun x => (p*width q+L)*b < (nbr c S B x).card)) :
    Hub c S B R p (L*b) := by
  let U := sel S (fun x => (p*width q+L)*b < (nbr c S B x).card)
  have sub : U ⊆ S := fun _ hx => (mem_sel.mp hx).1
  let F (x y : V) := (nbr c S B x \ sel S (R y)).card ≤ width q*b
  have ex : ∃ x ∈ U, p < count U (F x) := by
    by_contra! k
    have bound : ∀ x ∈ U, ∑ _y ∈ sel U (F x), (1:ℕ) ≤ p := by
      intro x hx
      simpa [count] using k x hx
    have := weighted_tail H P U sub (fun _ => 1) bound
    simp only [sum_const,smul_eq_mul,mul_one] at this
    exact not_le_of_gt many this
  obtain ⟨z,hz,h⟩ := ex
  obtain ⟨I,si,ci⟩ := exists_subset_card_eq (s := (sel U (F z)).erase z) (n := p)
    (by unfold count at h
        rw [card_erase_eq_ite]
        split <;> omega)
  let N := nbr c S B z
  let D := I.biUnion (fun y => N \ sel S (R y))
  have cost : D.card ≤ p*(width q*b) := by
    rw [← ci]
    exact card_biUnion_le.trans (times I _ fun _ hy => (mem_sel.mp (mem_erase.mp (si hy)).2).2)
  refine ⟨z,sub hz,I,fun _ hy => sub (mem_sel.mp (mem_erase.mp (si hy)).2).1,
    ci,fun h' => (mem_erase.mp (si h')).1 rfl,N \ D,sdiff_subset,?_,?_⟩
  · have large : (p*width q+L)*b < N.card := (mem_sel.mp hz).2
    have le := card_le_card_sdiff_add_card (s := N) (t := D)
    linarith only [large,le,cost]
  intro x hx y hy
  obtain ⟨ny,no⟩ := mem_sdiff.mp hy
  by_contra e
  exact no (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨ny,fun k => e (mem_sel.mp k).2⟩⟩)

/-- In the second outcome every u chosen rows work simultaneously.
There is no forbidden-subgraph or symmetry assumption on R. -/
theorem hub_or_full (H : Caps c S B b A) (P : Outside c S q R)
    (diag : ∀ x, ¬ R x x)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (hh : 3 ≤ h) (hs : 1 ≤ s) (fine : (s+1)^6 ≤ 8192*b^5)
    (large : cutoff q u h ≤ b) (few : multiplier q u h*(s+1) ≤ b)
    (price : (multiplier q u h*(s+1))^2*S.card ≤ b^3)
    (excess : clippedFactor q (p*width q+L)*b^2 + 4*p*S.card < mass c S B) :
    Hub c S B R p (L*b) ∨ Full R S u (20*h^2*(s+1)) := by
  let K := p*width q+L
  let U := sel S (fun x => K*b < (nbr c S B x).card)
  by_cases many : 2*p < U.card
  · exact .inl (hub_of_many H P many)
  right
  let T := S \ U
  have sub : T ⊆ S := sdiff_subset
  have bound : (S \ T).card ≤ 2*p := by
    apply le_trans _ (le_of_not_gt many)
    exact card_le_card fun _ hx => by
      obtain ⟨x,y⟩ := mem_sdiff.mp hx
      exact by_contra fun z => y (mem_sdiff.mpr ⟨x,z⟩)
  have clip (x : V) (hx : x ∈ T) : (nbr c T B x).card ≤ K*b :=
    (card_le_card (filter_subset_filter _ sub)).trans
      (le_of_not_gt fun z => (mem_sdiff.mp hx).2 (mem_sel.mpr ⟨sub hx,z⟩))
  have drop : mass c S B ≤ mass c T B + 2*(2*p*S.card) :=
    (mass_drop H.sym B sub).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((times _ _ (fun _ _ => card_le_card (filter_subset ..))).trans
        (Nat.mul_le_mul_right S.card bound))) _)
  have O : Outside c T q R := ⟨P.L,fun x hx y hy => P.size x (sub hx) y (sub hy),
    fun x hx y hy no z hz => P.hit x (sub hx) y (sub hy) no z (sub hz)⟩
  have fail : ¬ Control R T q b (multiplier q u h*(s+1)) (fun _ => 0) := by
    intro thin
    have n := card_le_card sub
    have m := clipped_mass (H.sub sub Subset.rfl) O diag thin few (n.trans cap)
      ((Nat.mul_le_mul_left A n).trans size) ((Nat.pow_le_pow_left n 3).trans room)
      ((Nat.mul_le_mul_left _ n).trans price) clip
    unfold K at m
    linarith only [m,excess,drop]
  obtain ⟨Y,sy,cy,all⟩ := deep_pool hh hs fine large fail
  exact ⟨Y,sy.trans sub,cy,fun I si ci =>
    (all I si ci).trans_le (card_le_card (fun _ hz => mem_sel.mpr ⟨sub (mem_sel.mp hz).1,(mem_sel.mp hz).2⟩))⟩

end Rainbow.Routes
