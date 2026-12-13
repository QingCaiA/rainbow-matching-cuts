import Rainbow.ForkPool
import Rainbow.MatchExtend
import Rainbow.SafeGrove
import Rainbow.Core

/-! The asymmetric branch needs only the independent-set and matching cut.
The forest and all its incident protected colours are chosen before the matching is routed. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {W E V C : Type*} [Fintype W] [Fintype E] {a b : E → W}
    {c : V → V → C} {K : Finset W} {D : Finset E} {S U P : Finset V} {F B : Finset C}
    {q h m A : ℕ}

structure MatchingCut (a b : E → W) (K : Finset W) (D : Finset E) : Prop where
  indep : ∀ i, a i ∈ K → b i ∉ K
  inside : D ⊆ internal a b Kᶜ
  forest : Wood a b D
  paired : ∀ i ∈ internal a b Kᶜ \ D, ∀ j ∈ internal a b Kᶜ \ D, ∀ x,
    End a b i x → End a b j x → i = j

theorem cut_form : Crown.Feasible a b ↔ ∃ K D, MatchingCut a b K D := by
  constructor
  · rintro ⟨I,M,r⟩
    let K := univ.filter I
    have ok (x : W) : x ∈ K ↔ I x := by simp [K]
    let D := (internal a b Kᶜ).filter fun i => ¬ M i
    have use (i) (hi : i ∈ internal a b Kᶜ \ D) : M i :=
      by_contra fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩)
    refine ⟨K,D,fun i u v => r.independent i ((ok _).mp u) ((ok _).mp v),
      filter_subset _ _,?_,fun i u j v x => r.matching i j x (use i u) (use j v)⟩
    intro L p J sub ends
    apply r.forest L p J
    intro i hi
    obtain ⟨t,no⟩ := mem_filter.mp (sub hi)
    obtain ⟨l,g⟩ := mem_internal.mp t
    exact ⟨⟨fun u => mem_compl.mp l ((ok _).mpr u),fun u => mem_compl.mp g ((ok _).mpr u),no⟩,ends i hi⟩
  rintro ⟨K,D,r⟩
  refine ⟨(· ∈ K),(· ∈ internal a b Kᶜ \ D),r.indep,?_,fun i j x u v => r.paired i u j v x,?_⟩
  · intro i hi
    obtain ⟨l,g⟩ := mem_internal.mp (mem_sdiff.mp hi).1
    exact ⟨mem_compl.mp l,mem_compl.mp g⟩
  intro L p J ends
  apply r.forest L p J _ (fun i hi => (ends i hi).2)
  intro i hi
  obtain ⟨l,g,inc⟩ := (ends i hi).1
  exact by_contra fun e => inc (mem_sdiff.mpr ⟨mem_internal.mpr ⟨mem_compl.mpr l,mem_compl.mpr g⟩,e⟩)

noncomputable def reserveSize (h : ℕ) := Shielded.cost h*h + 1

variable [DecidableEq V] [DecidableEq C] [Fintype C]

theorem matching_hub (H : Caps c S B m A) (dis : Disjoint S P)
    (ne : ∀ i, a i ≠ b i) (cut : MatchingCut a b K D)
    (big : 2*Fintype.card W + 5*Fintype.card E + F.card + 4 ≤ h)
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card ≤ q)
    (subU : U ⊆ S) (clean : ∀ z ∈ U, (spoiled c S h m z).card ≤ m)
    (hub : Hub c U B (Rich c q) K.card (reserveSize h*m)) :
    Done c a b P F := by
  obtain ⟨z,hz,I,iu,ci,_,Y,st,ct,all⟩ := hub
  let T := Y \ spoiled c S h m z
  have ty : T ⊆ Y := sdiff_subset
  have sub : T ⊆ S := fun _ hy => subU (mem_nbr.mp (st (ty hy))).1
  have sub' := insert_subset (subU hz) sub
  have sep : z ∉ T := fun ht => (mem_nbr.mp (st (ty ht))).2.1 rfl
  have fit : Shielded.cost h * (h*m) ≤ T.card := by
    have b := card_le_card_sdiff_add_card (s := Y) (t := spoiled c S h m z)
    change Y.card ≤ T.card + _ at b
    rw [reserveSize,add_mul,one_mul,mul_assoc] at ct
    have := clean z hz
    omega
  have rev (x) (hx : x ∈ T) : count T (clash c S h z x) ≤ m := by
    apply le_trans (card_le_card (filter_subset_filter _ sub))
    exact le_of_not_gt fun e => (mem_sdiff.mp hx).2 (mem_sel.mpr ⟨sub hx,e⟩)
  have le : m ≤ h*m := Nat.le_mul_of_pos_left _ (by omega)
  have cap (i : C) : mass c T {i} ≤ 2*(h*m*(h*m)) :=
    ((mass_mono sub (Subset.refl _)).trans (H.all i)).trans
      (Nat.mul_le_mul_left _ (H.sq.trans (by rw [sq]; exact Nat.mul_le_mul le le)))
  have slope (x : V) (hx : x ∈ T) : mass c (insert z T) {c z x} ≤ 2*(h*m) :=
    (mass_mono sub' (Subset.refl _)).trans ((H.small _ (mem_nbr.mp (st (ty hx))).2.2).trans
      (Nat.mul_le_mul_left 2 le))
  obtain ⟨r,v,loc,inj,old,inside,ready,unused,free,lab,protect⟩ :=
    Shielded.safe_grove (F := F) rev le_rfl H.sym cap slope sep cut.forest ne
      (by omega) fit (H.pos.trans le)
  have avoid (x) (hx : x ∈ T) : x ∉ I := fun xi => distinct (all _ xi _ (ty hx)) rfl
  have ic : I.card ≤ Fintype.card W := ci.le.trans (card_le_univ _)
  obtain ⟨v',ok,stay,safe,_⟩ := extend_matching (P := fun _ => I) (L := fun _ => F) (z := z)
    cut.inside old (fun _ hi => sub (inside _ hi))
    (fun i hi => ⟨avoid _ (inside i hi),free i hi⟩)
    (fun i hi x hx y => by rw [H.sym (r y)]; exact protect i hi x hx y)
    (fun x y eq => lab ((H.sym _ _).trans (eq.trans (H.sym _ _))))
    (fun _ _ x _ => by rw [H.sym]; exact unused x)
    cut.paired (fun i _ => ready _ _ (ne i)) (by intro i _; dsimp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥K) (β := ↥I) (by simp [ci])
  let l (x : W) := if hx : x ∈ K then (e ⟨x,hx⟩).val else z
  have read (x : W) (hx : x ∈ K) : l x = (e ⟨x,hx⟩).val := dif_pos hx
  have mono : Set.InjOn l ↑K := by
    intro x hx y hy eq
    rw [read x hx,read y hy] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  have la (x : W) (hx : x ∈ K) : l x ∈ I := by rw [read x hx]; exact (e _).property
  have empty : internal a b K = ∅ := eq_empty_of_forall_not_mem
    fun i hi => cut.indep i (mem_internal.mp hi).1 (mem_internal.mp hi).2
  have lp : Placed c a b l (fun _ => z) (internal a b K) := by
    rw [empty]; constructor <;> simp
  have ra (x) (_ : x ∈ Kᶜ) : r x ∈ S \ I := mem_sdiff.mpr ⟨sub (loc x),avoid _ (loc x)⟩
  have dt : Disjoint I (S \ I) := disjoint_left.mpr fun _ hx v => (mem_sdiff.mp v).2 hx
  have colors (i) (hi : i ∈ internal a b Kᶜ) := (safe i hi).2
  exact join_sides mono inj.injOn la ra lp ok (by simp [empty])
    (fun i hi => mem_sdiff.mpr ⟨stay i hi,(safe i hi).1⟩)
    (by simp [empty]) (by simpa [inks,empty] using colors)
    dt (dis.mono_left (iu.trans subU)) (dis.mono_left sdiff_subset)
    (fun x hx y _ => all _ (la x hx) _ (ty (loc y))) room

end Rainbow.Routes
