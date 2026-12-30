import Rainbow.Realize
import Rainbow.Core

namespace Rainbow.Realization
open Finset Crown
variable {V : Type*} [DecidableEq V] {k n : ℕ}
  {A B : Finset V} {c d : V → V → Fin k}

theorem sparse_glue (i : Fin k)
    (l : SparsePalette c (· ∈ A)) (r : SparsePalette d (· ∈ B)) :
    SparsePalette (glue A c d i) (· ∈ A ∪ B) := by
  classical
  intro T hT sub
  let L := T ∩ A
  let R := T \ A
  have onR (x : V) (hx : x ∈ R) := (mem_union.mp (sub x (mem_sdiff.mp hx).1)).resolve_left
    (mem_sdiff.mp hx).2
  have card : L.card + R.card = T.card := card_inter_add_card_sdiff T A
  by_cases all : ∀ x ∈ T, x ∈ A
  · obtain ⟨P,small,hit⟩ := l T hT all
    exact ⟨P,small,fun x hx y hy e => by
      simpa only [glue,if_pos (all x hx),if_pos (all y hy)] using hit x hx y hy e⟩
  push_neg at all
  obtain ⟨b,hb,nb⟩ := all
  by_cases none : ∀ x ∈ T, x ∉ A
  · obtain ⟨P,small,hit⟩ := r T hT (fun x hx => onR x (mem_sdiff.mpr ⟨hx,none x hx⟩))
    exact ⟨P,small,fun x hx y hy e => by
      simpa only [glue,if_neg (none x hx),if_neg (none y hy)] using hit x hx y hy e⟩
  push_neg at none
  obtain ⟨a,ha,ya⟩ := none
  obtain ⟨P,ps,pc⟩ := l L ⟨a,mem_inter.mpr ⟨ha,ya⟩⟩ (fun _ e => (mem_inter.mp e).2)
  obtain ⟨Q,qs,qc⟩ := r R ⟨b,mem_sdiff.mpr ⟨hb,nb⟩⟩ onR
  refine ⟨insert i (P ∪ Q),(card_insert_le ..).trans_lt (by have := card_union_le P Q; omega),?_⟩
  intro x hx y hy e
  unfold glue
  split_ifs with u v v
  · exact mem_insert_of_mem (mem_union_left _ (pc _ (mem_inter.mpr ⟨hx,u⟩) _
      (mem_inter.mpr ⟨hy,v⟩) e))
  · exact mem_insert_self ..
  · exact mem_insert_self ..
  exact mem_insert_of_mem (mem_union_right _ (qc _ (mem_sdiff.mpr ⟨hx,u⟩) _
    (mem_sdiff.mpr ⟨hy,v⟩) e))

/-- Adapted from Realization.on_set, carrying the palette invariant. -/
theorem spare (hk : 1 ≤ k) {w : Fin k → ℕ} (p : Plan n w) (S : Finset V)
    (hs : S.card = n) :
    ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c S {i} = 2*w i) ∧ SparsePalette c (· ∈ S) := by
  induction p generalizing S with
  | @single n small =>
    have eq := card_le_one.mp (hs.le.trans small)
    let c : V → V → Fin k := fun _ _ => ⟨0, hk⟩
    refine ⟨c, fun _ _ => rfl, fun i => ?_, ?_⟩
    · have emp : pairs c S {i} = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        rintro ⟨x,y⟩ h
        obtain ⟨hx,hy,ne,_⟩ := mem_pairs.mp h
        exact ne (eq x hx y hy)
      simp [mass, emp]
    intro T hT sub
    exact ⟨∅,by simpa using card_pos.mpr hT,fun x hx y hy e =>
      (e (eq _ (sub x hx) _ (sub y hy))).elim⟩
  | @join a b f g i _ _ left right =>
    obtain ⟨A, sub, ha⟩ := le_card_iff_exists_subset_card.mp (show a ≤ S.card by omega)
    let B := S \ A
    have hU : A ∪ B = S := union_sdiff_of_subset sub
    have hd : Disjoint A B := disjoint_sdiff
    have hb : B.card = b := by
      have := card_union_of_disjoint hd
      rw [hU] at this
      omega
    obtain ⟨c, sc, wc, nc⟩ := left A ha
    obtain ⟨d, sd, wd, nd⟩ := right B hb
    refine ⟨glue A c d i, glue_sym sc sd A i, ?_, ?_⟩
    · intro j
      have m := glue_mass hd c d i j
      rw [hU, wc, wd, ha, hb] at m
      dsimp only
      omega
    · simpa only [hU] using sparse_glue i nc nd

end Rainbow.Realization
