import Rainbow.StairLaw
import Rainbow.Subdivide
/-! An edge of the base is counted with its own index, including parallel copies. -/
noncomputable section
namespace Rainbow.Stairs
open Finset Routes
open scoped Classical
variable {W E V C : Type*} [Fintype W] [Fintype E] {a b : E → W} {c : V → V → C}

noncomputable def incident (a b : E → W) (U : Finset W) (u : W) :=
  univ.filter (fun i => a i ∈ U ∧ b i ∈ U ∧ End a b i u)

def Split (a b : E → W) :=
  ∃ s : W → Bool, ∀ t, ∀ U : Finset W, U.Nonempty → (∀ u ∈ U, s u = t) →
    ∃ u ∈ U, (incident a b U u).card ≤ limit t

theorem necessary (law : Controlled c) (ne : ∀ i, a i ≠ b i)
    (copy : Graph.Copy c univ (Adj a b)) : Split a b := by
  obtain ⟨s,r,P,small,rule⟩ := law
  obtain ⟨f,_,rain⟩ := copy
  let g (v : W) := f (.inl v)
  let h (i : E) := f (.inr i)
  have diff (i : E) : c (g (a i)) (h i) ≠ c (g (b i)) (h i) := by
    intro e
    rcases rain (.inl (a i)) (mem_univ _) (.inr i) (mem_univ _) (.inl rfl)
      (.inl (b i)) (mem_univ _) (.inr i) (mem_univ _) (.inr rfl) e with u|u
    · exact ne i (Sum.inl.inj u.1)
    cases u.1
  refine ⟨s ∘ g,fun t U un all => ?_⟩
  obtain ⟨u,hu,top⟩ := exists_max_image U (r ∘ g) un
  refine ⟨u,hu,?_⟩
  have col (i) (hi : i ∈ incident a b U u) : c (g u) (h i) ∈ P (g u) := by
    obtain ⟨_,A,B,H⟩ := mem_filter.mp hi
    rcases H with e|e
    · exact rule _ (g (b i)) ((all _ hu).trans (all _ B).symm) (top _ B) _ (e.symm ▸ diff i)
    exact rule _ (g (a i)) ((all _ hu).trans (all _ A).symm) (top _ A) _ (e.symm ▸ (diff i).symm)
  have cap := small (g u)
  rw [show s (g u) = t from all _ hu] at cap
  apply le_trans _ cap
  apply card_le_card_of_injOn (fun i => c (g u) (h i)) col
  intro i hi j hj e
  have hi' : End a b i u := (mem_filter.mp hi).2.2.2
  have hj' : End a b j u := (mem_filter.mp hj).2.2.2
  rcases rain (.inl u) (mem_univ _) (.inr i) (mem_univ _) hi'
    (.inl u) (mem_univ _) (.inr j) (mem_univ _) hj' e with z|z
  · exact Sum.inr.inj z.2
  cases z.1

theorem upper (ne : ∀ i, a i ≠ b i) (bad : ¬Split a b) {k : ℕ} (hk : 1 ≤ k) :
    Graph.Universal univ (Adj a b) k (800000*k) := by
  intro n large w sum
  obtain ⟨c,s,wt,law⟩ := realise hk large w sum
  exact ⟨c,s,wt,fun cp => bad (necessary law ne cp)⟩

def Complete (a b : E → W) := ∀ u v, u ≠ v → ∃ i, End a b i u ∧ End a b i v

omit [Fintype W] in
lemma floor_degree (cl : Complete a b) {U : Finset W} {u : W} (hu : u ∈ U) :
    U.card ≤ (incident a b U u).card + 1 := by
  let other (i) := if u = a i then b i else a i
  have sub : U.erase u ⊆ (incident a b U u).image other := by
    intro v hv
    obtain ⟨d,ht⟩ := mem_erase.mp hv
    obtain ⟨i,one,two⟩ := cl u v d.symm
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_,?_,one⟩,?_⟩
    · rcases one with h|h
      · exact h ▸ hu
      rcases two with l|l
      · exact l ▸ ht
      exact (d (l.trans h.symm)).elim
    · rcases one with h|h
      · rcases two with l|l
        · exact (d (l.trans h.symm)).elim
        exact l ▸ ht
      exact h ▸ hu
    unfold other
    rcases one with h|h <;> rcases two with l|l
    · exact (d (l.trans h.symm)).elim
    · rw [if_pos h,l]
    · rw [if_neg (show u ≠ a i from fun z => d (l.trans z.symm)),l]
    exact (d (l.trans h.symm)).elim
  have b := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem hu] at b
  omega

theorem complete_obstruction (cl : Complete a b) (big : 6 ≤ Fintype.card W) : ¬Split a b := by
  rintro ⟨s,low⟩
  have side (t) : (univ.filter (fun i => s i = t)).card ≤ limit t + 1 := by
    rcases (univ.filter (fun i => s i = t)).eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨u,hu,deg⟩ := low t _ h (fun _ i => (mem_filter.mp i).2)
    exact (floor_degree cl hu).trans (Nat.add_le_add_right deg 1)
  have u := side true
  have v := side false
  have cover : (univ : Finset W) ⊆ univ.filter (fun i => s i = true) ∪
      univ.filter (fun i => s i = false) := by
    intro i _
    cases h : s i <;> simp [h]
  have z := (card_le_card cover).trans (card_union_le ..)
  rw [card_univ] at z
  simp only [limit,if_true,Bool.false_eq_true,if_false] at u v
  omega

end Rainbow.Stairs
