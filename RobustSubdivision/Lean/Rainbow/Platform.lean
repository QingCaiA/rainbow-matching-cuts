import Rainbow.Concentration
/-! A subdivision of K₆ minus one edge. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Diamond
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {θ : C} {T U : Finset (V × V)} {z : V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}

variable {x y w s v : V} {J : Finset C} {b : ℕ}


def clan (c : V → V → C) (θ : C) (S : Finset V) (z : V) := sel S (Mute c θ z)

def bench (c : V → V → C) (θ : C) (S X : Finset V) (z : V) :=
  sel (clan c θ S z) fun v => ∀ w ∈ X, c v w = c z w ∧ Rich c 50 v w

def Served (c : V → V → C) (θ : C) (S X : Finset V) (z y : V) :=
  ∀ v ∈ bench c θ S X z, Rich c 50 v y

def group (c : V → V → C) (θ : C) (S X : Finset V) (z : V) :=
  sel (clan c θ S z) fun v => Near c X z v

structure HubData (c : V → V → C) (θ : C) (S : Finset V) (B : Finset C) (b A : ℕ)
    (z : V) (X : Finset V) : Prop where
  caps : Caps c S B b A
  root : z ∈ S
  mask : X ⊆ nbr c S B z
  huge : 10^12*b < X.card
  total : 100*b^2 < (group c θ S X z).card*X.card
  short : S.card ≤ A
  no : ¬Safe c θ
  live : θ ∉ B
  rich : ∀ w ∈ X, Rich c 50 z w
  avail : 4 < (bench c θ S X z).card

lemma omit_cost (_H : Caps c S B b A) (sub : X ⊆ nbr c S B z) (live : θ ∉ B)
    (same : Mute c θ z v) :
    count X (Diff c z v) ≤ (nbr c S {θ} v).card+1 := by
  apply le_trans _ (card_insert_le v _)
  apply card_le_card
  intro w hw
  obtain ⟨a,e⟩ := mem_sel.mp hw
  obtain ⟨u,i,k⟩ := mem_nbr.mp (sub a)
  by_cases g : v = w
  · exact mem_insert.mpr (.inl g.symm)
  exact mem_insert_of_mem (mem_nbr.mpr ⟨u,g,mem_singleton.mpr <| by_contra fun f =>
    (e.resolve_left g) (same w i g (fun l => live (l ▸ k)) f)⟩)

lemma platform (H : Caps c S B b A) (live : θ ∉ B) (no : ¬Safe c θ)
    (short : S.card ≤ A) (size : A*S.card ≤ b^3) (space : S.card^3 ≤ b^4)
    (many : (mediumCost+1000000)*b^2 < mass c S B) :
    ∃ z X, HubData c θ S B b A z X := by
  let R := sel S fun x => (nbr c S B x).card ≤ 2*10^12*b
  have rs : R ⊆ S := fun _ h => (mem_sel.mp h).1
  have le := card_le_card rs
  have low : mass c R B < mediumCost*b^2 := by
    by_contra! fail
    exact no (medium live (H.sub rs Subset.rfl) (le.trans short) ((Nat.mul_le_mul_left A le).trans size)
      ((Nat.pow_le_pow_left le 3).trans space) (fun _ h =>
        (card_le_card (filter_subset_filter _ rs)).trans (mem_sel.mp h).2) fail)
  let L := S \ R
  have ls : L ⊆ S := sdiff_subset
  let D := sel L fun x => b < (nbr c S {θ} x).card
  let G := L \ D
  have gs : G ⊆ S := sdiff_subset.trans ls
  have bd : D.card*b ≤ 2*A := (below D b (fun _ h => (mem_sel.mp h).2.le)).trans
    ((total_rows Subset.rfl (fun _ h => ls (mem_sel.mp h).1) _).trans (H.all θ))
  have cap : D.card*S.card ≤ 2*b^2 := by
    apply Nat.le_of_mul_le_mul_right _ H.pos
    linarith only [Nat.mul_le_mul_right S.card bd,size]
  have paid := (times D S.card (fun v _ => show (nbr c S B v).card ≤ S.card from
    card_filter_le ..)).trans cap
  have total : 100000*b^2 < ∑ x ∈ G, (nbr c S B x).card := by
    have t := mass_drop H.sym B rs
    change mass c S B ≤ mass c R B + 2 * ∑ x ∈ L, (nbr c S B x).card at t
    have dl : D ⊆ L := fun _ h => (mem_sel.mp h).1
    rw [← sum_sdiff dl] at t
    unfold G
    linarith only [t,low,many,paid,Nat.zero_le (b^2)]
  have high (v) (hv : v ∈ G) : 2*10^12*b < (nbr c S B v).card :=
    lt_of_not_ge fun h => (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (mem_sel.mpr ⟨gs hv,h⟩)
  obtain ⟨z,hz,U,us,prod,big,near⟩ := focus H live no short (fun _ => Subset.rfl) gs
    (fun v h => by have := high v h;omega) total
  let W := nbr c S B z
  have wide : 2*10^12*b < W.card := high _ hz
  have bp := H.pos
  have inside := us.trans gs
  have match' (v) (h : v ∈ U) : Mute c θ z v := by
    by_contra bad
    obtain ⟨w,p,f,g⟩ := speak bad
    exact no (near_join H (gs hz) (X := W) Subset.rfl (by omega) p f g
      (rich_near H (inside h) Subset.rfl (by omega)
        (near v h)) inside big near)
  have close (v) (h : v ∈ U) : count W (Diff c z v) ≤ b+1 := by
    apply (omit_cost H Subset.rfl live (match' _ h)).trans
    exact Nat.add_le_add_right (le_of_not_gt (fun e => (mem_sdiff.mp (us h)).2
      (mem_sel.mpr ⟨(mem_sdiff.mp (us h)).1,e⟩))) _
  obtain ⟨T,tu,ct⟩ := exists_subset_card_eq (show 5 ≤ U.card by omega)
  let E (v) := sel W (fun w => Diff c z v w ∨ ¬Rich c 50 v w)
  have price (v) (hv : v ∈ T) : (E v).card ≤ b+1+5100*b := by
    have e : E v ⊆ sel W (Diff c z v) ∪ sel (nbr c S B v) (fun w => ¬ Rich c 50 v w) := by
      intro w hw
      obtain ⟨a,d⟩ := mem_sel.mp hw
      by_cases g : Diff c z v w
      · exact mem_union_left _ (mem_sel.mpr ⟨a,g⟩)
      obtain ⟨s,_,k⟩ := mem_nbr.mp a
      have eq : c z w = c v w := by_contra fun l => g (.inr l)
      exact mem_union_right _ (mem_sel.mpr ⟨mem_nbr.mpr ⟨s,fun u => g (.inl u),eq ▸ k⟩,d.resolve_left g⟩)
    exact (card_le_card e).trans ((card_union_le ..).trans (Nat.add_le_add (close _ (tu hv))
      (or_self_iff.mp (dichotomy H (inside (tu hv)) (inside (tu hv))))))
  let F := sel W fun w => ¬Rich c 50 z w
  let X := W \ (F ∪ T.biUnion E)
  have xs : X ⊆ W := sdiff_subset
  have len : W.card ≤ X.card + (5100*b+5*(b+1+5100*b)) := by
    have p : F.card ≤ 5100*b := or_self_iff.mp (dichotomy H (gs hz) (gs hz))
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left ((card_union_le ..).trans
      (Nat.add_le_add p (card_biUnion_le.trans ((times T _ price).trans (by rw [ct]))))) X.card)
  have huge : 10^12*b < X.card := by omega
  have sub : U ⊆ group c θ S X z := by
    intro v hv
    refine mem_sel.mpr ⟨mem_sel.mpr ⟨inside hv,match' v hv⟩,?_⟩
    have k := (csub xs (fun _ _ g => g)).trans (close v hv)
    unfold Near
    omega
  refine ⟨z,X,H,gs hz,xs,huge,?_,short,no,live,?_,?_⟩
  · change 400*b^2 < U.card*W.card at prod
    linarith only [prod,Nat.mul_le_mul_left U.card (show W.card ≤ 2*X.card by omega),
      Nat.mul_le_mul_right X.card (card_le_card sub),Nat.zero_le (b^2)]
  · exact fun w h => by_contra fun d => (mem_sdiff.mp h).2 (mem_union_left _
      (mem_sel.mpr ⟨xs h,d⟩))
  have into : T ⊆ bench c θ S X z := by
    intro v hv
    refine mem_sel.mpr ⟨mem_sel.mpr ⟨inside (tu hv),match' _ (tu hv)⟩,fun w hw => ?_⟩
    have e : ¬(Diff c z v w ∨ ¬Rich c 50 v w) := fun h => (mem_sdiff.mp hw).2
      (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_sel.mpr ⟨xs hw,h⟩⟩))
    exact ⟨by_contra fun l => e (.inl (.inr (Ne.symm l))),by_contra fun l => e (.inr l)⟩
  exact lt_of_lt_of_le (by omega : 4 < T.card) (card_le_card into)

end Rainbow.Diamond
