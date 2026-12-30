import Rainbow.Frames
import Rainbow.ColumnMatch
import Rainbow.Crossing
/-! K₅ with a separate middle vertex on each edge. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Pent
open Routes Book Routes.Port
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {T U : Finset (V × V)} {z : V} {S X Y : Finset V}
    {B : Finset C} {m q k p d u A D M : ℕ}


variable {x y w s v : V}
def Link (c : V → V → C) (x y w : V) :=
  x ≠ w ∧ y ≠ w ∧ c x w ≠ c y w

set_option maxHeartbeats 1000000 in
lemma fork (H : Caps c S B d A) (hs : s ∈ S) (path : Link c x y w)
    (sx : s ≠ x) (sy : s ≠ y) (sw : s ≠ w)
    (xs : X ⊆ nbr c S B s) (big : 10^6*d < X.card)
    (cross : ∀ u ∈ X, Rich c 40 x u ∧ Rich c 40 y u) :
    Graph.Copy c univ Target := by
  let Z := X.erase w
  let F := ({c x w,c y w} : Finset C)
  have sub : Z ⊆ X := erase_subset _ _
  have zs : Z ⊆ S := fun _ h => (mem_nbr.mp (xs (sub h))).1
  have size : Fintype.card (Fin 5) + F.card ≤ 10 := by
    have fe : F.card ≤ 2 := (card_insert_le ..).trans (by simp)
    rw [Fintype.card_fin];omega
  have cap (i) : mass c Z {i} ≤ 2*(d*d) := (mass_mono zs (Subset.refl _)).trans
    ((H.all i).trans (by rw [← sq];exact Nat.mul_le_mul_left _ H.sq))
  have fib (i) : count Z (fun t => c s t = i) ≤ d := by
    by_cases inB : i ∈ B
    · apply le_trans _ (degree_bound H.sym hs (H.small i inB))
      apply card_le_card
      intro u h
      obtain ⟨a,b⟩ := mem_sel.mp h
      exact mem_nbr.mpr ⟨zs a,(mem_nbr.mp (xs (sub a))).2.1,mem_singleton.mpr b⟩
    have nil : sel Z (fun t => c s t = i) = ∅ := eq_empty_iff_forall_not_mem.mpr fun _ u =>
      inB ((mem_sel.mp u).2 ▸ (mem_nbr.mp (xs (sub (mem_sel.mp u).1))).2.2)
    simp only [count,nil,card_empty,Nat.zero_le]
  have diag (t) (ht : t ∈ Z) : (nbr c Z {c s t} t).card ≤ d :=
    (card_le_card (filter_subset_filter _ zs)).trans (degree_bound H.sym (zs ht)
      (H.small _ (mem_nbr.mp (xs (sub ht))).2.2))
  have large : Shielded.cost 10*d ≤ Z.card := by
    have eq := card_erase_eq_ite (a := w) (s := X)
    unfold Z Shielded.cost
    rw [eq]
    split <;> omega
  obtain ⟨f,loc,inj,labels,_,clear,free,skip,uniq⟩ := Shielded.labelled_forest
    (X := Fin 5) (Bad := fun _ _ => False) (d := 0) along_sym along_no along_thin
    (by simp) (by simp [count,sel]) H.sym cap fib diag (by omega) size large H.pos
  have cr (i) := cross (f i) (sub (loc i))
  have wx (i) : f i ≠ w := (mem_erase.mp (loc i)).1
  have ss (i) : f i ≠ s := (mem_nbr.mp (xs (sub (loc i)))).2.1.symm
  have xl (i) := distinct (cr i).1
  have yl (i) := distinct (cr i).2
  have xy : x ≠ y := fun h => path.2.2 (congrArg (fun u => c u w) h)
  have good : [f 0,f 1,f 2,f 3,f 4,s].Nodup := by
    have n : [f 0,f 1,f 2,f 3,f 4].Nodup :=
      path_nodup (l := [0,1,2,3,4]) inj (by decide)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,
      List.nodup_nil,and_true] at n ⊢
    exact ⟨⟨n.1.1,n.1.2.1,n.1.2.2.1,n.1.2.2.2,ss _⟩,
      ⟨n.2.1.1,n.2.1.2.1,n.2.1.2.2,ss _⟩,⟨n.2.2.1.1,n.2.2.1.2,ss _⟩,
      ⟨n.2.2.2,ss _⟩,ss _⟩
  have hx := path.1
  have hy := path.2.1
  refine fork_finish H.sym ⟨(cr 0).1,(cr 2).1,(cr 4).1⟩ ⟨(cr 0).2,(cr 2).2,(cr 4).2⟩
    ?_ (chain_colors f F H.sym labels clear free skip uniq rfl path.2.2)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,
    true_and,and_true] at good ⊢
  exact ⟨⟨hx,xy,xl _,xl _,xl _,xl _,xl _,sx.symm⟩,
    ⟨hy.symm,(wx _).symm,(wx _).symm,(wx _).symm,(wx _).symm,(wx _).symm,sw.symm⟩,
    ⟨yl _,yl _,yl _,yl _,yl _,sy.symm⟩,good⟩

lemma junction (H : Caps c S B d A) (hs : s ∈ S) (path : Link c x y w)
    (sx : s ≠ x) (sy : s ≠ y) (sw : s ≠ w)
    (xs : X ⊆ nbr c S B s) (big : 10^7*d < X.card)
    (hx : count X (fun u => ¬Rich c 40 x u) ≤ 4100*d)
    (hy : count X (fun u => ¬Rich c 40 y u) ≤ 4100*d) :
    Graph.Copy c univ Target := by
  let R (u) := Rich c 40 x u ∧ Rich c 40 y u
  have enough := split_count R (fun u => ¬Rich c 40 x u ∨ ¬Rich c 40 y u)
    (U := X) (fun _ _ => by unfold R;tauto)
  have size : 10^6*d < (sel X R).card := by
    have paid := enough.trans (Nat.add_le_add_left (unions hx hy) _)
    unfold count at paid
    omega
  exact fork H hs path sx sy sw (fun _ h => xs (mem_sel.mp h).1) size (fun _ h => (mem_sel.mp h).2)

lemma dichotomy (H : Caps c S B d A) (hx : x ∈ S) (hy : y ∈ S) :
    count (nbr c S B x) (fun u => ¬ Rich c 40 y u) ≤ 4100*d ∨
    count (nbr c S B y) (fun u => ¬ Rich c 40 x u) ≤ 4100*d := by
  obtain ⟨O⟩ := off_rich c S 40
  have h (s t) : count (nbr c S B s) (fun u => ¬ Rich c 40 t u) ≤
      (nbr c S B s \ sel S (Rich c 40 t)).card :=
    card_le_card fun _ u => mem_sdiff.mpr ⟨(mem_sel.mp u).1,fun e =>
      (mem_sel.mp u).2 (mem_sel.mp e).2⟩
  exact (alternative H O hx hy).imp (fun a => (h _ _).trans a) (fun a => (h _ _).trans a)

end Rainbow.Pent
