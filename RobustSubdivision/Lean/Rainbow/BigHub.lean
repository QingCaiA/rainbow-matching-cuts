import Rainbow.Platform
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


namespace HubData
variable (H : HubData c θ S B b A z X)
include H

lemma hz : z ∈ clan c θ S z := mem_sel.mpr ⟨H.root,fun _ _ _ _ _ => rfl⟩
lemma sub : X ⊆ S := fun _ h => (mem_nbr.mp (H.mask h)).1
lemma bz : z ∈ bench c θ S X z := mem_sel.mpr ⟨H.hz,fun w h => ⟨rfl,H.rich w h⟩⟩
lemma spare (w : V) : ∃ s ∈ bench c θ S X z, s ≠ z ∧ s ≠ w := by
  obtain ⟨s,m,g,l,_⟩ := pick_row H.avail z w w w
  exact ⟨s,m,g,l⟩

lemma common (_xs : x ∈ S) (bad : ¬Mute c θ x y) (sub : Y ⊆ X)
    (rich : ∀ w ∈ Y, Rich c 50 x w ∧ Rich c 50 y w) : Y.card ≤ 10^5*b := by
  by_contra! large
  obtain ⟨w,p,f,g⟩ := speak bad
  obtain ⟨s,hs,sx,sw,sy,_⟩ := pick_row H.avail x w y y
  obtain ⟨t,ht,tx,tw,ty,ts⟩ := pick_row H.avail x w y s
  have pts : [x,w,y,s,t].Nodup := by
    simp [p.1,p.2.1.symm,p.ne,sx.symm,sw.symm,sy.symm,tx.symm,tw.symm,ty.symm,ts.symm]
  have sv := (mem_sel.mp hs).2
  have tv := (mem_sel.mp ht).2
  apply H.no
  refine pair_join H.caps (mem_sel.mp (mem_sel.mp hs).1).1 p f g pts ?_ large
    (fun v h => (tv v (sub h)).1.trans (sv v (sub h)).1.symm) rich
  intro v h
  have a := sv v (sub h)
  exact mem_nbr.mpr ⟨H.sub (sub h),distinct a.2,a.1.symm ▸ (mem_nbr.mp (H.mask (sub h))).2.2⟩

lemma few (xs : x ∈ S) (out : x ∉ clan c θ S z) :
    count X (Rich c 50 x) ≤ 2*10^6*b :=
  (H.common H.root (fun h => out (mem_sel.mpr ⟨xs,h⟩)) (Y := sel X (Rich c 50 x))
    (fun _ h => (mem_sel.mp h).1) (fun _ h => ⟨H.rich _ (mem_sel.mp h).1,(mem_sel.mp h).2⟩)).trans
    (by omega)

lemma silent (hx : x ∈ group c θ S X z) (hy : y ∈ group c θ S X z) : Mute c θ x y := by
  have wide := H.huge
  have p := H.caps.pos
  have see {v : V} (h : v ∈ group c θ S X z) :=
    rich_near H.caps (mem_sel.mp (mem_sel.mp h).1).1 H.mask (by omega) (mem_sel.mp h).2
  by_contra bad
  let P (w) := Rich c 50 x w ∧ Rich c 50 y w
  have low := H.common (mem_sel.mp (mem_sel.mp hx).1).1 bad
    (Y := sel X P) (fun _ h => (mem_sel.mp h).1) (fun _ h => (mem_sel.mp h).2)
  have a := see hx
  have b := see hy
  have loss := (split_count (U := X) P (fun w => ¬ Rich c 50 x w ∨ ¬ Rich c 50 y w)
    (fun _ _ => by unfold P;tauto)).trans (Nat.add_le_add low (unions (le_refl _) (le_refl _)))
  omega

lemma widthZ : (group c θ S X z).card ≤ 6*(Nat.sqrt A+1)+1 := by
  let Z := group c θ S X z
  have sub : Z ⊆ S := fun _ h => (mem_sel.mp (mem_sel.mp h).1).1
  have pick (u : V) : ∃ D : Finset C, D.card ≤ 2 ∧
      ∀ v ∈ Z, u ∈ Z → v ≠ u → c v u ∈ D := by
    by_cases k : ∃ w ∈ Z, w ≠ u ∧ c w u ≠ θ
    · obtain ⟨w,hw,n,g⟩ := k
      refine ⟨{θ,c w u},(card_insert_le ..).trans (by simp),fun v hv _ j => ?_⟩
      by_cases e : c v u = θ
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_singleton.mpr (H.silent hv hw u j n e g))
    exact ⟨{θ},by simp,fun v hv _ j => mem_singleton.mpr
      (by_contra fun e => k ⟨v,hv,j,e⟩)⟩
  choose D size ok using pick
  let P (u v) := u ≠ v ∧ c u v ∈ (univ : Finset C) ∧ c u v ∈ D u ∧ c u v ∈ D v
  have up : (∑ u ∈ Z, count Z (P u)) ≤ 3*Z.card*2*(Nat.sqrt A+1) :=
    Book.both sub D (fun i _ => H.caps.all i) (fun i _ => size i) (Nat.lt_succ_sqrt _).le
  have row (u) (hu : u ∈ Z) : Z.card-1 ≤ count Z (P u) := by
    rw [← card_erase_of_mem hu]
    apply card_le_card
    intro v hv
    obtain ⟨n,g⟩ := mem_erase.mp hv
    exact mem_sel.mpr ⟨g,n.symm,mem_univ _,(H.caps.sym v u) ▸ ok u v g hu n,ok v u hu g n.symm⟩
  have bound := (below Z _ row).trans up
  change Z.card ≤ _
  by_cases e : Z.card = 0
  · omega
  have q : Z.card-1 ≤ 6*(Nat.sqrt A+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero e)
    linarith only [bound]
  omega

lemma amount : 5*b^2 < ((group c θ S X z).card/8)*X.card := by
  have k := H.total
  have x := (card_le_card H.sub).trans (H.short.trans H.caps.sq)
  have g : (group c θ S X z).card < (group c θ S X z).card/8*8+8 := Nat.lt_div_mul_add (by decide)
  linarith only [k,x,Nat.mul_le_mul_right X.card g,Nat.zero_le (b^2)]

lemma room : (group c θ S X z).card/8 ≤ Nat.sqrt A+1 := by have := H.widthZ;omega

lemma enough : (group c θ S X z).card/8 ≤ b+1 := by
  have l : Nat.sqrt A ≤ b := Nat.mul_self_le_mul_self_iff.mp
    ((Nat.sqrt_le _).trans (by rw [← sq];exact H.caps.sq))
  have := H.room
  omega

lemma small (xs : x ∈ S) (out : x ∉ clan c θ S z) :
    count X (fun w => w ∈ nbr c S B x) ≤ 3*10^6*b := by
  have low := or_self_iff.mp (dichotomy H.caps xs xs)
  let T := sel X fun w => w ∈ nbr c S B x
  have sub : T ⊆ X := fun _ h => (mem_sel.mp h).1
  have su : T ⊆ nbr c S B x := fun _ h => (mem_sel.mp h).2
  have f := (split_count (U := T) (Rich c 50 x) (fun w => ¬Rich c 50 x w)
    (fun _ _ => em _)).trans (Nat.add_le_add
      ((csub sub (fun _ _ a => a)).trans (H.few xs out))
      ((csub su (fun _ _ a => a)).trans low))
  change T.card ≤ _
  omega

lemma by_z (v) : count X (fun w => c z w = v) ≤ b := by
  by_cases small : v ∈ B
  · apply le_trans _ (degree_bound H.caps.sym H.root (H.caps.small v small))
    apply card_le_card
    intro w h
    obtain ⟨hw,e⟩ := mem_sel.mp h
    obtain ⟨hs,n,_⟩ := mem_nbr.mp (H.mask hw)
    exact mem_nbr.mpr ⟨hs,n,mem_singleton.mpr e⟩
  have nil : sel X (fun w => c z w = v) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro w h
    obtain ⟨hw,e⟩ := mem_sel.mp h
    exact small (e ▸ (mem_nbr.mp (H.mask hw)).2.2)
  simp only [count,nil,card_empty,Nat.zero_le]

lemma dominant (xs : x ∈ S) (out : x ∉ clan c θ S z) (poor : ¬Served c θ S X z x) :
    ∃ i, X.card ≤ 100*count X (fun t => c x t = i) := by
  unfold Served at poor
  push_neg at poor
  obtain ⟨v,hv,miss⟩ := poor
  have vs := (mem_sel.mp (mem_sel.mp hv).1).1
  obtain ⟨O⟩ := off_rich c S 50
  let F := O.L v x
  have size : F.card ≤ 50 := O.size _ vs _ xs
  have price : count X (fun t => c z t ∈ F) ≤ 50*b :=
    (by_label X F _ (c z) b (fun _ _ h => h)
      (fun i _ => (smaller (fun _ _ e => e.2)).trans (H.by_z i))).trans
        (Nat.mul_le_mul_right _ size)
  by_contra! bad
  have fee : count X (fun t => c x t ∈ F) ≤ 50*(X.card/100) :=
    (by_label X F _ (c x) (X.card/100) (fun _ _ h => h)
      (fun i _ => (smaller (fun _ _ e => e.2)).trans (by have := bad i;omega))).trans
        (Nat.mul_le_mul_right _ size)
  have l : count X (fun t => x = t) ≤ 1 :=
    card_le_one.mpr fun _ h _ k => (mem_sel.mp h).2.symm.trans (mem_sel.mp k).2
  have all : X.card ≤ 1+(3*10^6*b+(50*b+50*(X.card/100))) := by
    have g := unions l (unions (H.small xs out) (unions price fee))
    apply le_trans _ g
    apply le_of_eq
    symm
    apply all_count
    intro t ht
    obtain ⟨ts,_,u⟩ := mem_nbr.mp (H.mask ht)
    by_cases a : x = t
    · exact .inl a
    have vm := (mem_sel.mp hv).2 t ht
    rcases O.hit _ vs _ xs miss _ ts (distinct vm.2) a with e|e
    · exact .inr (.inl (mem_nbr.mpr ⟨ts,a,(vm.1.symm.trans e) ▸ u⟩))
    exact .inr (.inr (e.imp_left fun p => vm.1 ▸ p))
  have h := H.huge
  have p := H.caps.pos
  omega

end HubData
end Rainbow.Diamond
