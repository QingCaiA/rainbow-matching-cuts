import Rainbow.FiveClique

/-! Finite index certificates for the two remaining configurations. -/
noncomputable section
namespace Rainbow.Pent
open Finset Routes

abbrev Positions := W → ℕ
abbrev Centres := E → ℕ
abbrev Colours := E → Bool → ℕ

noncomputable def endAt (e : E) (h : Bool) := if h then b e else a e

abbrev Pattern (n k : ℕ) (p : Positions) (g : Centres) (u : Colours) (on : E → Bool) :=
  (∀ x, p x < n) ∧ (∀ x y, p x = p y → x = y) ∧
  (∀ e, on e = true → g e < n) ∧ (∀ e, on e = true → ∀ x, g e ≠ p x) ∧
  (∀ e f, on e = true → on f = true → g e = g f → e = f) ∧
  (∀ e t, on e = true → u e t < k) ∧
  ∀ e t f v, on e = true → on f = true → u e t = u f v → e = f ∧ t = v

lemma index_unique {V : Type*} {l : List V} {x : V} {i j : ℕ}
    (nd : l.Nodup) (hi : i < l.length) (hj : j < l.length)
    (eq : l.getD i x = l.getD j x) : i = j := by
  change (l[i]?).getD x = (l[j]?).getD x at eq
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at eq
  exact (nd.get_inj_iff).mp (show l.get ⟨i,hi⟩ = l.get ⟨j,hj⟩ from eq) |>
    congrArg Fin.val

theorem pattern_copy {V C : Type*} {c : V → V → C}
    {p : Positions} {g : Centres} {u : Colours} {on : E → Bool}
    {P : List V} {F : List C} (v : V) (i : C)
    (sym : ∀ x y, c x y = c y x) (vp : P.Nodup) (fp : F.Nodup)
    (check : Pattern P.length F.length p g u on)
    (read : ∀ e, on e = true → ∀ t, c (P.getD (p (endAt e t)) v) (P.getD (g e) v) =
      F.getD (u e t) i)
    (rest : ∀ e, on e = false → Rich c 40 (P.getD (p (a e)) v) (P.getD (p (b e)) v)) :
    Graph.Copy c univ Target := by
  obtain ⟨po,pi,go,sep,gi,uo,ui⟩ := check
  let r (x) := P.getD (p x) v
  let m (e) := P.getD (g e) v
  let K := univ.filter (fun e => on e = true)
  have get (e) (he : e ∈ K) := (mem_filter.mp he).2
  have mono : Function.Injective r :=
    fun x y h => pi _ _ (index_unique vp (po x) (po y) h)
  have hx {e x} (h : End a b e x) : ∃ t, x = endAt e t :=
    h.elim (fun w => ⟨false,w⟩) (fun w => ⟨true,w⟩)
  have pre : Routes.Placed c a b r m K := by
    refine ⟨fun e he x h => sep _ (get _ he) _ (index_unique vp (go _ (get _ he)) (po x) h),
      fun e he f hf h => gi e f (get _ he) (get _ hf)
        (index_unique vp (go e (get _ he)) (go f (get _ hf)) h),?_⟩
    intro e he f hf x y a' b' eq
    obtain ⟨t,rfl⟩ := hx a'
    obtain ⟨w,rfl⟩ := hx b'
    have s := (read e (get _ he) t).symm.trans (eq.trans (read f (get _ hf) w))
    obtain ⟨rfl,rfl⟩ := ui _ _ _ _ (get _ he) (get _ hf) (index_unique fp
      (uo _ _ (get _ he)) (uo _ _ (get _ hf)) s)
    exact ⟨rfl,rfl⟩
  have more (e) (he : e ∉ K) : Rich c 40 (r (a e)) (r (b e)) :=
    rest e (Bool.eq_false_iff.mpr fun t => he (mem_filter.mpr ⟨mem_univ _,t⟩))
  obtain ⟨m',p',_,_⟩ := extend_paths (P := fun _ => ∅) (L := fun _ => ∅)
    pre (by simp [Clear]) more (by intros; simp [sizes.1,sizes.2.1]) univ (subset_univ _)
  exact realize_copy sym mono p'

noncomputable def triple (i j k : ℕ) (t : I) : ℕ := if t = 0 then i else if t = 1 then j else k
lemma three (t : I) : t = 0 ∨ t = 1 ∨ t = 2 := (by decide : ∀ t : I, t = 0 ∨ t = 1 ∨ t = 2) t

namespace Fork
-- P = p, w, p', x0, x1, x2, x3, x4, s
-- F = pw,p'w,x0x1,x2x1,x2x3,x4x3,x4s,x0s
noncomputable def pol : Positions := fun x => Option.elim x 0
  (fun y => Option.elim y 2 (triple 3 5 7))
noncomputable def mid : Centres := Sum.elim (Sum.elim (fun _ => 0) (triple 4 6 8)) (fun _ => 1)
noncomputable def ink : Colours := Sum.elim
  (Sum.elim (fun _ _ => 0) (fun i t => 2+2*i.val+t.toNat)) (fun _ t => t.toNat)
noncomputable def active : E → Bool := Sum.elim
  (Sum.elim (fun _ => false) (fun _ => true)) (fun x => x.isNone)
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem check : Pattern 9 8 pol mid ink active := by
  unfold Pattern
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide
end Fork

namespace Outer
-- P = w2,t2,w1,t1,x1,r,x2,y1,y2,s,z
-- F = w2t2,x1t2,w2s,w1t1,x2t1,w1s,x1r,x2r,x1y1,y1w1,x2y2,y2w2
-- poles z; x1; x2, w1, w2.
noncomputable def pol : Positions := fun x => Option.elim x 10
  (fun y => Option.elim y 4 (triple 6 2 0))
noncomputable def mid : Centres := Sum.elim (Sum.elim (triple 5 7 1) (triple 3 9 8)) (fun _ => 0)
noncomputable def ink : Colours := Sum.elim
  (Sum.elim (fun j t => if t then triple 7 9 0 j else triple 6 8 1 j)
    (fun j t => if t then triple 3 2 10 j else triple 4 5 11 j)) (fun _ _ => 0)
noncomputable def active : E → Bool := Sum.elim (fun _ => true) (fun _ => false)
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem check : Pattern 11 12 pol mid ink active := by
  unfold Pattern
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide
end Outer
end Rainbow.Pent
