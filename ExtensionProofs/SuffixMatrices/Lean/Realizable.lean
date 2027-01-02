import RankMap
open Finset
open scoped Classical
noncomputable section
namespace Rainbow.Stairs.Converse
open Routes
variable {W E : Type} {a b : E → W} {s : W → Bool} {r : W → ℕ}
  {F : W → E → Bool} {i j : E} {x y : W}

noncomputable def lead (a b : E → W) (r : W → ℕ) (i : E) :=
  if r (a i)<r (b i) then b i else a i

def owns (a b : E → W) (s : W → Bool) (r : W → ℕ) (x : W) (i : E) :=
  s (a i)=s (b i) ∧ lead a b r i=x

noncomputable def sideOf (a b : E → W) (s : W → Bool) (r : W → ℕ) (F : W → E → Bool) :
    W ⊕ E → Bool :=
  Sum.elim s (fun i => if s (a i)=s (b i) then F (lead a b r i) i else true)

noncomputable def stage (a b : E → W) (s : W → Bool) (r : W → ℕ) :
    W ⊕ E → ℕ :=
  Sum.elim (fun x => 2*r x) (fun i =>
    if s (a i)=s (b i) then 2*r (lead a b r i)-1 else 2*(r (a i)+r (b i))+1)

lemma lead_end (a b : E → W) (r : W → ℕ) (i : E) :
    End a b i (lead a b r i) ∧ r (a i)≤r (lead a b r i) ∧ r (b i)≤r (lead a b r i) := by
  unfold lead End
  split
  · exact ⟨.inr rfl,by omega,le_rfl⟩
  exact ⟨.inl rfl,le_rfl,by omega⟩

lemma owner_big (ne : ∀ i, a i ≠ b i) (inj : Function.Injective r)
    (z : owns a b s r x i) : stage a b s r (.inr i)<stage a b s r (.inl x) := by
  have t := lead_end a b r i
  have u := inj.ne (ne i)
  simp only [stage,Sum.elim_inr,Sum.elim_inl,if_pos z.1]
  rw [← z.2]
  omega

lemma middle_big (inj : Function.Injective r) (e : End a b i x)
    (z : ¬owns a b s r x i) : stage a b s r (.inl x)<stage a b s r (.inr i) := by
  have t := lead_end a b r i
  simp only [stage,Sum.elim_inr,Sum.elim_inl]
  split
  · next h =>
    have p : r (lead a b r i) ≠ r x := fun eq => z ⟨h,inj eq⟩
    rcases e with rfl|rfl <;> omega
  rcases e with rfl|rfl <;> omega

noncomputable def payment (a b : E → W) (s : W → Bool) (r : W → ℕ) (F : W → E → Bool)
    (x : W) (i : E) : (W ⊕ E) × Bool :=
  if owns a b s r x i then (Sum.inl x,F x i)
  else (Sum.inr i,flag (sideOf a b s r F (Sum.inr i)) (s x))

lemma owner_mem [Fintype E] (e : End a b i x) (p : owns a b s r x i) :
    i ∈ active a b s r x := by
  have t := lead_end a b r i
  rw [p.2] at t
  exact mem_filter.mpr ⟨mem_univ _,e,p.1,t.2⟩

lemma middle_distinct (e : End a b i x) (d : End a b i y)
    (ox : ¬ owns a b s r x i) (oy : ¬ owns a b s r y i)
    (same : flag (sideOf a b s r F (Sum.inr i)) (s x)=
      flag (sideOf a b s r F (Sum.inr i)) (s y)) : x=y := by
  by_cases u : s (a i)=s (b i)
  · have t := (lead_end a b r i).1
    have l : lead a b r i ≠ x := fun h => ox ⟨u,h⟩
    have m : lead a b r i ≠ y := fun h => oy ⟨u,h⟩
    rcases e with rfl|rfl <;> rcases d with rfl|rfl <;> rcases t with t|t <;>
      first | rfl | exact (l t).elim | exact (m t).elim
  simp [sideOf,u,flag] at same
  rcases e with rfl|rfl <;> rcases d with rfl|rfl <;> first | rfl | exact (u same).elim | exact (u same.symm).elim

lemma unique_payment [Fintype E] (alloc : ∀ x, Set.InjOn (F x) ↑(active a b s r x))
    (e : End a b i x) (d : End a b j y) (same : payment a b s r F x i=payment a b s r F y j) :
    i=j ∧ x=y := by
  unfold payment at same
  split_ifs at same with p q q
  · obtain ⟨rfl,v⟩ := Prod.mk.inj same |>.imp_left Sum.inl.inj
    exact ⟨alloc _ (owner_mem e p) (owner_mem d q) v,rfl⟩
  · cases (Prod.mk.inj same).1
  · cases (Prod.mk.inj same).1
  obtain rfl := Sum.inr.inj (Prod.mk.inj same).1
  exact ⟨rfl,middle_distinct e d p q (Prod.mk.inj same).2⟩

variable [Fintype W] [Fintype E]

def Realizable (a b : E → W) :=
  ∃ (x y k : ℕ) (a' : Fin x → Fin k) (d : Fin x → ℕ) (p : Fin x → Fin k) (b' : Fin y → Fin k),
    x+y=Fintype.card W + Fintype.card E ∧ Monotone d ∧ (∀ i,d i≤y) ∧
    Graph.Copy (matrix a' d p b') univ (Adj a b)

theorem sufficient (ne : ∀ i, a i ≠ b i) (sp : Split a b) : Realizable a b := by
  obtain ⟨s,r,inj,_,cost⟩ := ranks sp
  obtain ⟨F,alloc,Y⟩ := assign cost
  let S := sideOf a b s r F
  obtain ⟨x,y,k,A,d,p,B,f,ink,sz,sorted,bound,j,m,link⟩ := encode S (stage a b s r)
  refine ⟨x,y,k,A,d,p,B,by simpa only [Fintype.card_sum] using sz,sorted,bound,?_⟩
  have account (x : W) (i : E) (e : End a b i x) :
      matrix A d p B (f (.inl x)) (f (.inr i))=ink (payment a b s r F x i) := by
    unfold payment
    split
    · next h =>
      rw [link _ _ (owner_big ne inj h)]
      have v : S (.inr i)=F x i := by simp [S,sideOf,h.1,h.2]
      rw [v]
      have u : S (.inl x)=s x := rfl
      rw [u]
      cases q : s x
      · rw [Y x q]
        rfl
      rfl
    · next h =>
      rw [symmetric,link _ _ (middle_big inj e h)]
      rfl
  apply realize_copy (f:=fun u => f (.inl u)) (g:=fun i => f (.inr i))
    (symmetric _ _ _ _) (fun _ _ e => Sum.inl.inj (j e))
  refine ⟨fun _ _ _ e => Sum.inr_ne_inl (j e),fun _ _ _ _ e => Sum.inr.inj (j e),?_⟩
  intro i _ l _ u v a b eq
  rw [account _ _ a,account _ _ b] at eq
  exact unique_payment alloc a b (m eq)

theorem suffix_iff (ne : ∀ i, a i ≠ b i) : Realizable a b ↔ Split a b := by
  refine ⟨?_,sufficient ne⟩
  rintro ⟨_,_,_,a',d,p,b',_,mono,_,copy⟩
  exact necessary (controlled a' d p b' mono) ne copy

end Rainbow.Stairs.Converse

