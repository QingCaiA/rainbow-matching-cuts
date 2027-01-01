import Rainbow.Six

/-! Finite index certificates for the three local placements. -/
noncomputable section
namespace Rainbow.Diamond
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

theorem pattern_copy {V C : Type*} {c : V → V → C} {θ : C}
    {p : Positions} {g : Centres} {u : Colours} {on : E → Bool}
    {P : List V} {F : List C} (v : V) (i : C)
    (_sym : ∀ x y, c x y = c y x) (vp : P.Nodup) (fp : (θ :: F).Nodup)
    (check : Pattern P.length F.length p g u on)
    (read : ∀ e, on e = true → ∀ t, c (P.getD (p (endAt e t)) v) (P.getD (g e) v) =
      F.getD (u e t) i)
    (rest : ∀ e, on e = false → Rich c 50 (P.getD (p (a e)) v) (P.getD (p (b e)) v)) :
    Safe c θ := by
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
    obtain ⟨rfl,rfl⟩ := ui _ _ _ _ (get _ he) (get _ hf) (index_unique (List.nodup_cons.mp fp).2
      (uo _ _ (get _ he)) (uo _ _ (get _ hf)) s)
    exact ⟨rfl,rfl⟩
  have more (e) (he : e ∉ K) : Rich c 50 (r (a e)) (r (b e)) :=
    rest e (Bool.eq_false_iff.mpr fun t => he (mem_filter.mpr ⟨mem_univ _,t⟩))
  have clear : Clear c a b r m (fun _ => ∅) (fun _ => {θ}) K := by
    refine fun e h => ⟨not_mem_empty _,fun x hxx g => ?_⟩
    obtain ⟨t,rfl⟩ := hx hxx
    have k := (read e (get e h) t).symm.trans (mem_singleton.mp g)
    apply (List.nodup_cons.mp fp).1
    rw [← k]
    have hl := uo e t (get e h)
    change (F[u e t]?).getD i ∈ F
    rw [List.getElem?_eq_getElem hl]
    exact List.getElem_mem hl
  obtain ⟨m',p',cl,_⟩ := extend_paths pre clear more (by intros; simp [sizes.1,sizes.2.1])
    univ (subset_univ _)
  exact ⟨r,m',mono,p',fun _ => not_mem_empty _,cl⟩

noncomputable def triple (i j k : ℕ) (t : I) : ℕ := if t = 0 then i else if t = 1 then j else k
lemma three (t : I) : t = 0 ∨ t = 1 ∨ t = 2 := (by decide : ∀ t : I, t = 0 ∨ t = 1 ∨ t = 2) t

namespace Three
-- P = x,w,y,r,v,s, f0,...,f4.  The missing edge is y-v.
-- F = xw,yw,xr,vr, 01,21,23,43,s4,s0.
noncomputable def pol : Positions := Sum.elim (fun i => if i then 4 else 2)
  (fun y => Option.elim y 0 (triple 6 8 10))
noncomputable def mid : Centres := Sum.elim (Sum.elim (fun _ => 0) (triple 7 9 5))
  (fun p => if p.1 then 3 else 1)
noncomputable def ink : Colours := Sum.elim
  (Sum.elim (fun _ _ => 0) (fun i t => 4+2*i.val+t.toNat))
  (fun p t => (if p.1 then 2 else 0) + (if t then 0 else 1))
noncomputable def active : E → Bool := Sum.elim
  (Sum.elim (fun _ => false) (fun _ => true)) (fun p => p.2.isNone)
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem check : Pattern 11 10 pol mid ink active := by
  unfold Pattern
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide
end Three

namespace Pair
-- P = x,w,y,s,t, f0,...,f6.  The missing edge is f0-f6.
-- F = xw,yw, 01,21,23,43,45,65, s0,s4,t6,t2.
-- The four core poles are x, y, f2 and f4.
noncomputable def pol : Positions := Sum.elim (fun i => if i then 11 else 5)
  (fun y => Option.elim y 0 (triple 2 7 9))
noncomputable def mid : Centres := Sum.elim (Sum.elim (fun _ => 1) (fun _ => 8))
  (fun p => Option.elim p.2 0 (if p.1 then triple 0 4 10 else triple 0 6 3))
noncomputable def ink : Colours := Sum.elim
  (Sum.elim (fun _ t => t.toNat) (fun _ t => 4+t.toNat))
  (fun p t => Option.elim p.2 0 (if p.1 then
    if t then triple 0 11 6 else triple 0 10 7
    else if t then triple 0 3 9 else triple 0 2 8))
noncomputable def active : E → Bool := Sum.elim
  (Sum.elim (fun i => decide (i = 0)) (fun i => decide (i = 1)))
  (fun p => Option.elim p.2 false (fun i => decide (i ≠ 0)))
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem check : Pattern 12 12 pol mid ink active := by
  unfold Pattern
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide
end Pair

namespace Outer
-- P = w2,t2,w1,t1,x1,r,x2,y1,y2,s,z,z'
-- F = w2t2,x1t2,w2s,w1t1,x2t1,w1s,x1r,x2r,x1y1,y1w1,x2y2,y2w2
noncomputable def pol : Positions := Sum.elim (fun i => if i then 11 else 10)
  (fun y => Option.elim y 4 (triple 6 2 0))
noncomputable def mid : Centres := Sum.elim (Sum.elim (triple 5 7 1) (triple 3 9 8)) (fun _ => 0)
noncomputable def ink : Colours := Sum.elim
  (Sum.elim (fun j t => if t then triple 7 9 0 j else triple 6 8 1 j)
    (fun j t => if t then triple 3 2 10 j else triple 4 5 11 j)) (fun _ _ => 0)
noncomputable def active : E → Bool := Sum.elim (fun _ => true) (fun _ => false)
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem check : Pattern 12 12 pol mid ink active := by
  unfold Pattern
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide
end Outer
end Rainbow.Diamond

