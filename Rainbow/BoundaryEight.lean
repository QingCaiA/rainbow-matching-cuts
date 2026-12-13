import Rainbow.Classes

/-! A matching cut need not yield a partition into two induced forests.
Only the structural tests are separated here. -/
noncomputable section
open Finset
namespace Rainbow.Routes.Eight
open scoped Classical

abbrev Tip := Bool × Fin 3
abbrev V := Bool ⊕ Tip
abbrev E := Tip ⊕ (Bool × Tip)
noncomputable def a : E → V := Sum.elim (fun p => .inr (p.1,Examples.first p.2)) (fun p => .inl p.1)
noncomputable def b : E → V := Sum.elim (fun p => .inr (p.1,Examples.last p.2)) (fun p => .inr p.2)
noncomputable def K : Finset V := univ.image Sum.inl
noncomputable def D : Finset E := univ.filter fun e => ∃ u i, e = .inl (u,i) ∧ i ≠ 2

theorem ne : ∀ i, a i ≠ b i := by
  rintro (⟨u,i⟩|p)
  · exact fun e => Examples.distinct 0 (.inl i)
      (congrArg Sum.inl (congrArg Prod.snd (Sum.inr.inj e)))
  exact fun e => by cases e

theorem simple : Simple a b := by
  rintro (⟨u,i⟩|⟨x,y⟩) (⟨v,j⟩|⟨z,w⟩) h <;>
    simp [a,b] at h ⊢
  · have tri : ∀ i j, (Examples.first i = Examples.first j ∧ Examples.last i = Examples.last j) ∨
        (Examples.first i = Examples.last j ∧ Examples.last i = Examples.first j) → i = j := by decide
    rcases h with ⟨⟨p,q⟩,_,s⟩|⟨⟨p,q⟩,_,s⟩
    · exact ⟨p,tri _ _ (.inl ⟨q,s⟩)⟩
    exact ⟨p,tri _ _ (.inr ⟨q,s⟩)⟩
  exact h

private lemma piece (e) (h : e ∈ D) :
    ∃ u i, i ≠ 2 ∧ a e = .inr (u,i) ∧ b e = .inr (u,2) := by
  obtain ⟨_,u,i,rfl,n⟩ := mem_filter.mp h
  exact ⟨u,i,n,by simp [a,Examples.first,n],by simp [b,Examples.last,n]⟩

private lemma extra {W H : Type*} [Fintype W] [Fintype H] {l r : H → W}
    {I : Finset W} {J : Finset H} {i : H} (h : i ∈ internal l r Iᶜ \ J) :
    l i ∉ I ∧ i ∉ J :=
  ⟨mem_compl.mp (mem_internal.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩

theorem cut : MatchingCut a b K D := by
  have only (e) (l : a e ∉ K) (m : e ∉ D) : ∃ u, e = .inl (u,2) := by
    rcases e with ⟨u,i⟩|p
    · exact ⟨u,by
        have eq : i = 2 := by_contra fun h => m (mem_filter.mpr ⟨mem_univ _,u,i,rfl,h⟩)
        rw [eq]⟩
    exact (l (mem_image_of_mem _ (mem_univ _))).elim
  constructor
  · rintro (i|p) _ <;> simp [b,K]
  · intro e h
    obtain ⟨u,i,_,l,r⟩ := piece e h
    rw [mem_internal,l,r]
    simp [K]
  · intro T p J sub ends
    rcases J.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simpa using card_pos.mpr p
    have inj : Set.InjOn a ↑J := by
      intro i hi k hk e
      obtain ⟨u,s,_,l,r⟩ := piece i (sub hi)
      obtain ⟨v,t,_,m,n⟩ := piece k (sub hk)
      rw [l,m] at e
      have d := (Prod.mk.inj (Sum.inr.inj e)).1
      exact simple i k (.inl ⟨l.trans (e.trans m.symm),by rw [r,n,d]⟩)
    have u : J.image a ⊆ T.erase (b j) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨_,_,n,l,_⟩ := piece i (sub hi)
      obtain ⟨_,_,_,_,r⟩ := piece j (sub hj)
      exact mem_erase.mpr ⟨fun e => n (Prod.mk.inj (Sum.inr.inj
        (l.symm.trans (e.trans r)))).2,(ends _ hi).1⟩
    rw [← card_image_of_injOn inj]
    exact (card_le_card u).trans_lt (card_lt_card (erase_ssubset (ends _ hj).2))
  intro i hi j hj x l g
  obtain ⟨u,rfl⟩ := only _ (extra hi).1 (extra hi).2
  obtain ⟨v,rfl⟩ := only _ (extra hj).1 (extra hj).2
  rcases l with rfl|rfl <;> rcases g with g|g <;>
    rw [show u = v from congrArg Prod.fst (Sum.inr.inj g)]

private lemma tri {T : Finset V} (w : trees a b T) (i j k : E)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (l : a i ∈ T) (r : b i ∈ T) (m : b j ∈ T)
    (x : a j = a i) (y : a k = b i) (z : b k = b j) : False := by
  let L : Finset V := {a i,b i,b j}
  let J : Finset E := {i,j,k}
  have s : L ⊆ T := by simp [L,insert_subset_iff,l,r,m]
  have f (p) (e : p ∈ J) : a p ∈ L ∧ b p ∈ L := by
    simp only [J,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl <;> simp [L,x,y,z]
  have q := w L (by simp [L]) J (fun _ h =>
    mem_internal.mpr ⟨s (f _ h).1,s (f _ h).2⟩) f
  have c : J.card = 3 := by simp [J,ij,ik,jk]
  have d : L.card ≤ 3 := (card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
  omega

private lemma needs {T : Finset V} (w : trees a b T) (u : Bool) :
    ∃ i, Sum.inr (u,i) ∉ T := by
  by_contra! h
  exact tri w (.inl (u,2)) (.inl (u,0)) (.inl (u,1))
    (by simp) (by simp) (by simp) (h 0) (h 1) (h 2) rfl rfl rfl

private lemma fork {T : Finset V} (w : trees a b T) {p : Bool} (x : Sum.inl p ∈ T)
    (u : Bool) {i j} (d : i ≠ j) (l : Sum.inr (u,i) ∈ T) (r : Sum.inr (u,j) ∈ T) : False := by
  have all : ∀ i j : Fin 3, i ≠ j → ∃ k,
      (Examples.first k = i ∧ Examples.last k = j) ∨
      (Examples.first k = j ∧ Examples.last k = i) := by decide
  have clean (k : Fin 3) (m : Sum.inr (u,Examples.first k) ∈ T)
      (n : Sum.inr (u,Examples.last k) ∈ T) : False :=
    tri w (.inr (p,u,Examples.first k)) (.inr (p,u,Examples.last k)) (.inl (u,k))
      (by have g : Examples.first k ≠ Examples.last k :=
            (show ∀ k, Examples.first k ≠ Examples.last k by decide) k
          simp [g]) (by simp) (by simp) x m n rfl rfl rfl
  obtain ⟨k,⟨f,g⟩|⟨f,g⟩⟩ := all i j d
  · exact clean k (f.symm ▸ l) (g.symm ▸ r)
  exact clean k (f.symm ▸ r) (g.symm ▸ l)

private lemma twin {T : Finset V} (w : trees a b T) (other : trees a b Tᶜ)
    (l : Sum.inl false ∈ T) (r : Sum.inl true ∈ T) : False := by
  obtain ⟨i,p⟩ := needs other false
  obtain ⟨j,q⟩ := needs other true
  have u : Sum.inr (false,i) ∈ T := by simpa using p
  have v : Sum.inr (true,j) ∈ T := by simpa using q
  let L : Finset V := {.inl false,.inl true,.inr (false,i),.inr (true,j)}
  let J : Finset E := {.inr (false,false,i),.inr (true,false,i),.inr (true,true,j),.inr (false,true,j)}
  have s : L ⊆ T := by simp [L,insert_subset_iff,l,r,u,v]
  have f (k) (h : k ∈ J) : a k ∈ L ∧ b k ∈ L := by
    simp only [J,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [a,b,L]
  have z := w L (by simp [L]) J (fun _ h =>
    mem_internal.mpr ⟨s (f _ h).1,s (f _ h).2⟩) f
  simp [J,L] at z

private lemma across {T : Finset V} (w : trees a b T) (other : trees a b Tᶜ)
    {p q : Bool} (l : Sum.inl p ∈ T) (r : Sum.inl q ∈ Tᶜ) : False := by
  have g (i j : Fin 3) (e : i ≠ j) (h : Sum.inr (false,i) ∈ T) :
      Sum.inr (false,j) ∉ T := fork w l _ e h
  have k (i j : Fin 3) (e : i ≠ j) (h : Sum.inr (false,i) ∉ T) :
      Sum.inr (false,j) ∈ T := by
    by_contra t
    exact fork other r _ e (mem_compl.mpr h) (mem_compl.mpr t)
  by_cases h : Sum.inr (false,0) ∈ T
  · exact fork other r _ (show (1:Fin 3) ≠ 2 by decide)
      (mem_compl.mpr (g 0 1 (by decide) h)) (mem_compl.mpr (g 0 2 (by decide) h))
  exact fork w l _ (show (1:Fin 3) ≠ 2 by decide) (k 0 1 (by decide) h) (k 0 2 (by decide) h)

theorem gap : Fintype.card V = 8 ∧ Crown.Feasible a b ∧ ¬ SplitWood a b := by
  refine ⟨by simp [V,Tip,Fintype.card_sum],cut_form.mpr ⟨K,D,cut⟩,?_⟩
  rintro ⟨T,w,g⟩
  have other : trees a b Tᶜ := by
    convert g using 2
    congr 2
    funext i j
    exact Subsingleton.elim _ _
  by_cases l : Sum.inl false ∈ T <;> by_cases r : Sum.inl true ∈ T
  · exact twin w other l r
  · exact across w other l (mem_compl.mpr r)
  · exact across w other r (mem_compl.mpr l)
  exact twin other (by rwa [compl_compl]) (mem_compl.mpr l) (mem_compl.mpr r)

end Rainbow.Routes.Eight
