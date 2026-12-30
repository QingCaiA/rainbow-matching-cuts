import Rainbow.Dynamic
/-! Each extension provides two paths even if one or both are unused.
The two old ends may coincide. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes.Port
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {m A k d q h : ℕ}
    {T U : Finset (V × V)}

structure Step (c : V → V → C) (S P : Finset V) (F : Finset C)
    (p : Bool → V) (x : V) (w : Bool → V) : Prop where
  root : x ∉ P
  loc : ∀ i, w i ∈ S ∧ w i ∉ P ∧ w i ≠ x
  distinct : Function.Injective w
  fresh : ∀ i z, z = x ∨ z = p i → c z (w i) ∉ F
  unique : ∀ i j z t, z = x ∨ z = p i → t = x ∨ t = p j →
    c z (w i) = c t (w j) → i = j ∧ z = t

lemma combine {S P : Finset V} {F : Finset C} {p : Bool → V} {x w y : V}
    (sym : ∀ a b, c a b = c b a)
    (sw : w ∈ S) (sy : y ∈ S) (pw : w ∉ P) (px : x ∉ P) (py : y ∉ P)
    (wx : w ≠ x) (wy : w ≠ y) (xy : x ≠ y)
    (h₀ : c (p false) w ∉ F)
    (h₁ : c w x ∉ insert (c (p false) w) F)
    (h₂ : c (p true) y ∉ insert (c (p false) w) F)
    (h₃ : c x y ∉ insert (c (p false) w) F)
    (a : c w x ≠ c (p true) y) (b : c w x ≠ c x y) (e : c (p true) y ≠ c x y) :
    Step c S P F p x (fun i => if i then y else w) := by
  rw [sym w x] at h₁ a b
  simp only [mem_insert,not_or] at h₁ h₂ h₃
  refine ⟨px,?_,?_,?_,?_⟩
  · rintro (_|_) <;> simp [sw,sy,pw,py,wx,xy.symm]
  · rintro (_|_) (_|_) <;> simp [wy,wy.symm]
  · rintro (_|_) z (rfl|rfl) <;> simp [h₀,h₁.2,h₂.2,h₃.2]
  · rintro (_|_) (_|_) z t (rfl|rfl) (rfl|rfl) <;>
      simp [h₁.1,Ne.symm h₁.1,h₂.1,Ne.symm h₂.1,h₃.1,Ne.symm h₃.1,a,a.symm,b,b.symm,e,e.symm]

variable {I : Finset V} {g : ℕ} [Fintype C]
    (H : Field c S B m A k) (R : Pool c S B m k q g d T I)
include H R

lemma exclude (hp : 1 ≤ h) (w t : V × V) (hw : w ∈ T) (ht : t ∈ T)
    (P : Finset V) (F : Finset C) (pc : P.card ≤ h+1) (fc : F.card ≤ h+1) :
    ∃ Z : Finset (V × V), Z.card ≤ h*(16*d) ∧ ∀ z ∈ T, z ∉ Z →
      z.1 ∉ P ∧ z.2 ∉ P ∧ c z.1 z.2 ∉ F ∧ c w.1 z.1 ∉ B ∧ c t.1 z.2 ∉ B := by
  let L := sel T (fun z => z.1 ∈ P ∨ z.2 ∈ P)
  let X := sel T (fun z => mark c z ∈ F)
  let Y := sel T (fun z => w.1 = z.1 ∨ c w.1 z.1 ∈ B)
  let A' := sel T (fun z => t.1 = z.2 ∨ c t.1 z.2 ∈ B)
  have hx : X.card ≤ F.card*(2*d) :=
    by_label T F _ (mark c) _ (fun _ _ e => e) fun i _ =>
      (smaller (fun _ _ a => a.2)).trans (marked H R i)
  obtain ⟨u,v⟩ := ends H R.sub
  have hy : Y.card ≤ 2*d := small_loss H R (u.1 w hw) u
  have ha : A'.card ≤ 2*d := small_loss H R (u.1 t ht) v
  refine ⟨(L ∪ X) ∪ (Y ∪ A'),?_,?_⟩
  · apply le_trans (card_union_le ..)
    apply le_trans (Nat.add_le_add (card_union_le ..) (card_union_le ..))
    have hl : L.card ≤ 2*P.card*d := two_projections H R P
    linarith only [hl,hx,hy,ha,Nat.mul_le_mul_right d pc,Nat.mul_le_mul_right d fc,
      Nat.mul_le_mul_right d hp,Nat.zero_le d]
  intro z hz out
  simp only [L,X,Y,A',mem_union,mem_sel,hz,true_and,not_or] at out
  exact ⟨out.1.1.1,out.1.1.2,out.1.2,out.2.1.2,out.2.2.2⟩

noncomputable def floorSet (c : V → V → C) (T : Finset (V × V)) (h d j : ℕ) :=
  (stage c T h d j).image Prod.fst

theorem sprout (hp : 1 ≤ h) {j : ℕ} (p : Bool → V)
    (live : ∀ i, p i ∈ floorSet c T h d (j+1))
    (P : Finset V) (F : Finset C) (pc : P.card ≤ h) (fc : F.card ≤ h) :
    ∃ x ∈ floorSet c T h d j, ∃ w : Bool → V, Step c S P F p x w := by
  obtain ⟨r,hr,ar⟩ := mem_image.mp (live false)
  obtain ⟨t,ht,at'⟩ := mem_image.mp (live true)
  obtain ⟨w,hw,out,old,_,ok⟩ := first H R hp hr (back ht) P F pc fc
  let P' := insert w.1 P
  let F' := insert (c r.1 w.1) F
  have pp : P'.card ≤ h+1 := (card_insert_le ..).trans (Nat.add_le_add_right pc _)
  have ff : F'.card ≤ h+1 := (card_insert_le ..).trans (Nat.add_le_add_right fc _)
  obtain ⟨Z,bd,avoid⟩ := exclude H R hp w t hw (back ht) P' F' pp ff
  obtain ⟨z,hz,nz,_,safe,free,diff⟩ := (mem_sel.mp ok).2 F' (by omega) Z bd
  have stagez := (mem_sdiff.mp hz).1
  have tz := back stagez
  obtain ⟨px,py,a,b,e⟩ := avoid z tz nz
  have f := rec_mem R.sub tz
  have c₁ : c w.1 z.1 ≠ c z.1 z.2 := fun u => b (u.symm ▸ f.2.2.2)
  have c₂ : c t.1 z.2 ≠ c z.1 z.2 := fun u => e (u.symm ▸ f.2.2.2)
  simp only [P',mem_insert,not_or] at px py
  refine ⟨z.1,mem_image_of_mem _ stagez,_,combine H.caps.sym (rec_mem R.sub hw).1 f.2.1
    out px.2 py.2 (Ne.symm px.1) (Ne.symm py.1) f.2.2.1 ?_ ?_ ?_ ?_ ?_ c₁ ?_⟩
  · rwa [← ar]
  · rw [← ar]; exact safe
  · rw [← ar,← at']; exact free
  · rw [← ar]; exact a
  · rw [← at']; exact diff
  rw [← at']; exact c₂

end Rainbow.Routes.Port
