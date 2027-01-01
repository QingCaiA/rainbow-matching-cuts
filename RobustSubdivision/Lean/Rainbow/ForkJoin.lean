import Rainbow.Frames
import Rainbow.ColumnMatch
import Rainbow.Crossing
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


variable {x y w s v : V}
def Link (c : V → V → C) (x y w : V) :=
  x ≠ w ∧ y ≠ w ∧ c x w ≠ c y w

lemma dichotomy (H : Caps c S B d A) (hx : x ∈ S) (hy : y ∈ S) :
    count (nbr c S B x) (fun u => ¬ Rich c 50 y u) ≤ 5100*d ∨
    count (nbr c S B y) (fun u => ¬ Rich c 50 x u) ≤ 5100*d := by
  obtain ⟨O⟩ := off_rich c S 50
  have h (s t) : count (nbr c S B s) (fun u => ¬ Rich c 50 t u) ≤
      (nbr c S B s \ sel S (Rich c 50 t)).card :=
    card_le_card fun _ u => mem_sdiff.mpr ⟨(mem_sel.mp u).1,fun e =>
      (mem_sel.mp u).2 (mem_sel.mp e).2⟩
  exact (alternative H O hx hy).imp (fun a => (h _ _).trans a) (fun a => (h _ _).trans a)


variable {t r : V} {n : ℕ}
abbrev Index (n : ℕ) := (Fin n × Fin n) ⊕ Fin n

noncomputable def laneInk (c : V → V → C) (s : V) (f : Fin n → V) : Index n → C :=
  Sum.elim (fun e => c (f e.1) (f e.2)) (fun i => c s (f i))

/-- The first coordinate of a path edge is always even. -/
def valid : Index n → Prop :=
  Sum.elim (fun e => Along e.1 e.2 ∧ e.1.val % 2 = 0 ∧ e.2.val % 2 = 1) (fun _ => True)

lemma map_append {α β : Type*} {l : List α} {a : List β} {f : α → β}
    (nd : a.Nodup) (nd' : l.Nodup)
    (inj : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j)
    (free : ∀ i ∈ l, f i ∉ a) : (a ++ l.map f).Nodup := by
  refine List.nodup_append.mpr ⟨nd,?_,?_⟩
  · exact List.Nodup.map_on inj nd'
  intro i hi h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact free j hj hi

set_option maxHeartbeats 1000000 in
lemma lane (H : Caps c S B d A) (hs : s ∈ S)
    (xs : X ⊆ nbr c S B s) (big : 10^5*d < X.card)
    (P : List V) (F : List C) (vp : P.Nodup) (fp : F.Nodup)
    (len : P.length ≤ 10) (sz : n + F.length ≤ 12)
    (J : List (Fin n)) (L : List (Index n)) (jn : J.Nodup) (ln : L.Nodup)
    (val : ∀ i ∈ L, valid i) :
    ∃ f : Fin n → V, (∀ i, f i ∈ X) ∧
      (P ++ J.map f).Nodup ∧ (F ++ L.map (laneInk c s f)).Nodup := by
  let Z := X \ P.toFinset
  have sub : Z ⊆ X := sdiff_subset
  have zs : Z ⊆ S := fun _ h => (mem_nbr.mp (xs (sub h))).1
  have size : Fintype.card (Fin n) + F.toFinset.card ≤ 12 := by
    rw [Fintype.card_fin]
    exact (Nat.add_le_add_left (List.toFinset_card_le F) _).trans sz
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
  have large : Shielded.cost 12*d ≤ Z.card := by
    have e : X.card ≤ Z.card+P.toFinset.card := card_le_card_sdiff_add_card
    have l := (List.toFinset_card_le P).trans len
    have dp := H.pos
    unfold Shielded.cost
    omega
  obtain ⟨f,loc,inj,labels,_,clear,free,skip,uniq⟩ := Shielded.labelled_forest
    (X := Fin n) (Bad := fun _ _ => False) (d := 0) along_sym along_no along_thin
    (by simp) (by simp [count,sel]) H.sym cap fib diag (by omega) size large H.pos
  refine ⟨f,fun i => sub (loc i),map_append vp jn (fun _ _ _ _ e => inj e)
    (fun i _ h => (mem_sdiff.mp (loc i)).2 (List.mem_toFinset.mpr h)),map_append fp ln ?_ ?_⟩
  · rintro (⟨i,j⟩|i) hi (⟨k,l⟩|k) hk e
    · obtain ⟨a,b,_⟩ := val _ hi
      obtain ⟨g,_,z⟩ := val _ hk
      rcases uniq i j a k l g e with ⟨rfl,rfl⟩|⟨rfl,_⟩
      · rfl
      change i.val % 2 = 0 at b
      change i.val % 2 = 1 at z
      omega
    · exact (skip i j (val _ hi).1 k e).elim
    · exact (skip k l (val _ hk).1 i e.symm).elim
    exact congrArg Sum.inr (labels e)
  rintro (⟨i,j⟩|i) hi h
  · exact free i j (val _ hi).1 (List.mem_toFinset.mpr h)
  exact clear i (List.mem_toFinset.mpr h)

set_option maxHeartbeats 1200000 in
lemma three_join (H : Caps c S B d A) (hs : s ∈ S)
    (pts : [x,w,y,r,v,s].Nodup) (cls : [θ,c x w,c y w,c x r,c v r].Nodup)
    (xs : X ⊆ nbr c S B s) (big : 10^5*d < X.card)
    (cross : ∀ u ∈ X, Rich c 50 x u ∧ Rich c 50 y u ∧ Rich c 50 v u) :
    Safe c θ := by
  let L : List (Index 5) := [.inl (0,1),.inl (2,1),.inl (2,3),.inl (4,3),.inr 4,.inr 0]
  have ok : ∀ i ∈ L, valid i := by
    simp [L,valid,Along]
    decide
  obtain ⟨f,loc,p,g⟩ := lane H hs xs big _ _ pts cls (by simp) (by simp)
    [0,1,2,3,4] L (by decide) (by unfold L;decide) ok
  exact three_finish f H.sym (fun i => cross _ (loc i)) p g

set_option maxHeartbeats 1200000 in
lemma pair_join (H : Caps c S B d A) (hs : s ∈ S) (path : Link c x y w) (free : c x w ≠ θ) (free' : c y w ≠ θ)
    (pts : [x,w,y,s,t].Nodup)
    (xs : X ⊆ nbr c S B s) (big : 10^5*d < X.card)
    (eq : ∀ u ∈ X, c t u = c s u)
    (cross : ∀ u ∈ X, Rich c 50 x u ∧ Rich c 50 y u) :
    Safe c θ := by
  let L : List (Index 7) := [.inl (0,1),.inl (2,1),.inl (2,3),.inl (4,3),
    .inl (4,5),.inl (6,5),.inr 0,.inr 4,.inr 6,.inr 2]
  have ok : ∀ i ∈ L, valid i := by
    simp [L,valid,Along]
    decide
  have cls : [θ,c x w,c y w].Nodup := by simp [path.2.2,free.symm,free'.symm]
  obtain ⟨f,loc,p,g⟩ := lane H hs xs big _ _ pts cls (by simp) (by simp)
    [0,1,2,3,4,5,6] L (by decide) (by unfold L;decide) ok
  refine pair_finish f H.sym (fun i => cross _ (loc i)) p ?_
  rw [eq _ (loc 6),eq _ (loc 2)]
  exact g

end Rainbow.Diamond
