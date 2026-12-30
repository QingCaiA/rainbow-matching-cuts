import Rainbow.CloseArc
import Rainbow.ExceptionBill
/-! Unconditional passage from a rainbow star and a sufficiently large
common set of rich columns to the literal subdivision of the join. -/
noncomputable section
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Fans
open Book Routes
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {T X P U U₀ S G : Finset V} {F B : Finset C}
    {r d A : ℕ} {v z : V} {R : V → V → Prop}

noncomputable def quota (r : ℕ) := 22+13*r
noncomputable def need (r d : ℕ) := spokeCost (quota r+2*r+3)*d + (2+2*r)

set_option maxHeartbeats 800000 in
theorem star_join (H : Caps c S B d A) (zs : z ∈ S) (diff : v ≠ z)
    (st : Arms c v z T X R U₀ r P F U)
    (cols : G ⊆ nbr c S B z) (big : need r d ≤ G.card)
    (centre : ∀ x ∈ G, Rich c (quota r) v x)
    (leaves : ∀ y ∈ T, ∀ x ∈ G, (∀ j ∈ U, R y j) → Rich c (quota r) y x) :
    Graph.Copy c univ (Target r) := by
  obtain ⟨vp,_,f,g,row,layout'⟩ := layout st
  obtain ⟨size,fsize,_⟩ := counts st
  let Z := G \ P
  have zx : Z ⊆ G := sdiff_subset
  have zS : Z ⊆ S := fun _ h => (mem_nbr.mp (cols (zx h))).1
  have out : z ∉ Z := fun h => (mem_nbr.mp (cols (zx h))).2.1 rfl
  have slope (x) (hx : x ∈ Z) : mass c (insert z Z) {c z x} ≤ 2*d :=
    (mass_mono (insert_subset zs zS) Subset.rfl).trans (H.small _ (mem_nbr.mp (cols (zx hx))).2.2)
  have cap (i) : mass c Z {i} ≤ 2*(d*d) := (mass_mono zS Subset.rfl).trans
    ((H.all i).trans (Nat.mul_le_mul_left _ (by rw [← sq];exact H.sq)))
  have a0 := sizes r
  have tot : Fintype.card (W r)+3*Fintype.card (E r) = quota r := by unfold quota;omega
  have fit : spokeCost (quota r+2*r+3)*d ≤ Z.card := by
    have a : G.card ≤ Z.card+P.card := card_le_card_sdiff_add_card
    unfold need at big
    omega
  obtain ⟨w,h,loc,inj,done,pts,ink⟩ := close_one (a := a r) (b := b r) (e := arc r) (J := tri r) (F := F) (X := Z) (m := d) (h := quota r+2*r+3) H.sym cap slope out
    (tri_wood r) (no_loop r) (by omega : Fintype.card (W r)+3*Fintype.card (E r)+F.card+3 ≤
      quota r+2*r+3) fit H.pos
  obtain ⟨fi,placed,paid⟩ := place_star layout'
  let I := P.erase z
  have live (x) (hx : x ∈ hub r) : poles v f x ∈ I := by
    rcases on_hub hx with rfl|⟨i,rfl⟩
    · exact mem_erase.mpr ⟨diff,vp⟩
    exact mem_erase.mpr ⟨(layout'.live i).2.2.2.1,(layout'.live i).1⟩
  have mid (i) (hi : i ∈ internal (a r) (b r) (hub r)) : mids v g i ∈ I := by
    obtain ⟨j,rfl⟩ := spoke hi
    exact mem_erase.mpr ⟨(layout'.live j).2.2.2.2.2,(layout'.live j).2.1⟩
  have dis : Disjoint I (insert z Z) := disjoint_left.mpr fun _ hi hj =>
    (mem_insert.mp hj).elim (mem_erase.mp hi).1
      (fun h => (mem_sdiff.mp h).2 (mem_erase.mp hi).2)
  have rich (x) (hx : x ∈ hub r) (y) (_ : y ∈ (hub r)ᶜ) :
      Rich c (quota r) (poles v f x) (w y) := by
    rcases on_hub hx with rfl|⟨i,rfl⟩
    · exact centre _ (zx (loc y))
    exact leaves (f i) (row i) _ (zx (loc y)) (layout'.see i)
  obtain ⟨x,y,xi,t,_,_⟩ := join_sides (a := a r) (b := b r) (K := hub r)
    (l := poles v f) (r := w) (u := mids v g) (v := h) (P := ∅) (F := ∅)
    (I := I) (T := insert z Z) (d := quota r) (c := c) fi inj.injOn live
    (fun t _ => mem_insert_of_mem (loc t)) placed done mid pts (by simp)
    (fun i hi u hu q => ink i hi u hu (paid ((mem_union.mp q).resolve_left (by simp))))
    dis (by simp) (by simp) rich (by rw [card_empty,card_empty,add_zero,add_zero,tot])
  exact realize_copy H.sym xi t

end Rainbow.Fans
