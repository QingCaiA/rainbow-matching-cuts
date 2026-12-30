import Rainbow.ForkPool
import Rainbow.Close
import Rainbow.Join

/-! The two alternative certificates may use different partitions. -/
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {W E V C : Type*} [Fintype W] [Fintype E] {a b : E → W}
    {c : V → V → C} {K J : Finset W} {D : Finset E} {S P : Finset V} {F B : Finset C}
    {q h s m A : ℕ}

variable [DecidableEq V] [DecidableEq C]

theorem hub_done [Fintype C] (H : Caps c S B m A) (dis : Disjoint S P)
    (ne : ∀ i, a i ≠ b i) (cut : Almost a b K D)
    (big : Fintype.card W + 3*Fintype.card E + F.card + 3 ≤ h)
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card ≤ q)
    (hub : Hub c S B (Rich c q) K.card (spokeCost h*m)) :
    Done c a b P F := by
  obtain ⟨z,hz,I,si,ci,out,T,st,ct,all⟩ := hub
  have sub : T ⊆ S := fun _ hy => (mem_nbr.mp (st hy)).1
  have sub' := insert_subset hz sub
  have sep : z ∉ T := fun ht => (mem_nbr.mp (st ht)).2.1 rfl
  have cap (i : C) : mass c T {i} ≤ 2*(m*m) :=
    ((mass_mono sub (Subset.refl _)).trans (H.all i)).trans
      (Nat.mul_le_mul_left _ (by simpa only [sq] using H.sq))
  have slope (x : V) (hx : x ∈ T) : mass c (insert z T) {c z x} ≤ 2*m :=
    (mass_mono sub' (Subset.refl _)).trans (H.small _ (mem_nbr.mp (st hx)).2.2)
  obtain ⟨r,v,loc,inj,old,inside,safe⟩ := close_one (F := F) H.sym cap slope sep
    cut ne big ct.le H.pos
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
  have dt : Disjoint I (insert z T) := by
    refine disjoint_left.mpr fun x hx e' => ?_
    rcases mem_insert.mp e' with rfl|ht
    · exact out hx
    exact distinct (all x hx x ht) rfl
  exact join_sides mono inj.injOn la (fun x _ => mem_insert_of_mem (loc x)) lp old
    (by simp [empty]) inside (by simp [empty]) (by simpa [inks,empty] using safe)
    dt (dis.mono_left si) (dis.mono_left sub') (fun x hx y _ => all _ (la x hx) _ (loc y)) room

/-- Two forests can be grown in sequence. Include all used middle
vertices when asking for a common neighbourhood. -/
theorem full_done (sym : ∀ x y, c x y = c y x)
    (cap : ∀ i, mass c S {i} ≤ 2*(s*s)) (dis : Disjoint S P)
    (ne : ∀ i, a i ≠ b i)
    (left : Wood a b (internal a b J)) (right : Wood a b (internal a b Jᶜ))
    (big : Fintype.card W + 5*Fintype.card E + F.card + 3 ≤ h)
    (room : Fintype.card W + 3*Fintype.card E + P.card + F.card ≤ q)
    (all : Full (Rich c q) S (Fintype.card W + Fintype.card E) (20*h^2*(s+1))) :
    Done c a b P F := by
  obtain ⟨U,su,cu,complete⟩ := all
  have small {Y : Finset V} (sub : Y ⊆ S) (i : C) : mass c Y {i} ≤ 2*(s*s) :=
    (mass_mono sub (Subset.refl _)).trans (cap i)
  obtain ⟨l,u,la,li,lp,lu,lf⟩ := grove (F := F) sym (small su) left ne (by omega : _ ≤ h) cu.le
  let X := univ.image l ∪ (internal a b J).image u
  have sub : X ⊆ U := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨y,_,rfl⟩ := mem_image.mp h; exact la y
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact lu i hi
  have cost : X.card ≤ Fintype.card W + Fintype.card E :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_le_univ _))
      (card_image_le.trans (card_le_univ _)))
  have fit : Fintype.card W + Fintype.card E ≤ U.card := by
    have hp : 1 ≤ h := by omega
    have e := Nat.le_self_pow (by decide : 2 ≠ 0) h
    have g := Nat.le_mul_of_pos_right (20*h^2) (Nat.succ_pos s)
    change 20*h^2 ≤ 20*h^2*(s+1) at g
    omega
  obtain ⟨I,xi,iu,ci⟩ := exists_subsuperset_card_eq sub cost fit
  let T := sel S (fun y => ∀ x ∈ I, Rich c q x y)
  have st : T ⊆ S := fun _ z => (mem_sel.mp z).1
  have dt : Disjoint I T := disjoint_left.mpr fun x hx tx =>
    distinct ((mem_sel.mp tx).2 x hx) rfl
  let L := F ∪ inks c a b l u (internal a b J)
  have size : Fintype.card W + 3*Fintype.card E + L.card + 3 ≤ h := by
    have e : L.card ≤ F.card + 2*Fintype.card E :=
      (card_union_le _ _).trans (Nat.add_le_add_left (inks_size ..) _)
    omega
  obtain ⟨r,v,ra,ri,rp,rv,rf⟩ := grove sym (small st) right ne size (complete I iu ci).le
  have inI (x : W) : l x ∈ I := xi (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  exact join_sides li.injOn ri.injOn (fun x _ => inI x) (fun x _ => ra x) lp rp
    (fun _ e => xi (mem_union_right _ (mem_image_of_mem _ e))) rv lf rf dt
    (dis.mono_left (iu.trans su)) (dis.mono_left st)
    (fun x _ y _ => (mem_sel.mp (ra y)).2 _ (inI x)) room

end Rainbow.Routes
