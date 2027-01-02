import Realizable

open Finset
namespace Rainbow.Stairs.Converse
open Routes
variable {W E : Type} [Fintype W] [Fintype E] {a b : E → W}

def Anywhere (a b : E → W) :=
  ∃ (x y k : ℕ) (a' : Fin x → Fin k) (d : Fin x → ℕ) (p : Fin x → Fin k) (b' : Fin y → Fin k),
    Monotone d ∧ (∀ i, d i ≤ y) ∧ Graph.Copy (matrix a' d p b') univ (Adj a b)

theorem fits (ne : ∀ i, a i ≠ b i) : Anywhere a b ↔ Split a b := by
  constructor
  · rintro ⟨_,_,_,a',d,p,b',mono,_,copy⟩
    exact necessary (controlled a' d p b' mono) ne copy
  intro sp
  obtain ⟨x,y,k,a',d,p,b',_,mono,bd,copy⟩ := sufficient ne sp
  exact ⟨x,y,k,a',d,p,b',mono,bd,copy⟩

theorem least_size (ne : ∀ i, a i ≠ b i) (sp : Split a b) :
    IsLeast {n : ℕ | ∃ (x y k : ℕ) (a' : Fin x → Fin k) (d : Fin x → ℕ)
        (p : Fin x → Fin k) (b' : Fin y → Fin k),
        x+y=n ∧ Monotone d ∧ (∀ i,d i≤y) ∧ Graph.Copy (matrix a' d p b') univ (Adj a b)}
      (Fintype.card W + Fintype.card E) := by
  refine ⟨sufficient ne sp,?_⟩
  rintro n ⟨x,y,k,a',d,p,b',rfl,_,_,f,h,_⟩
  have t : Function.Injective f := fun _ _ eq => h (mem_univ _) (mem_univ _) eq
  simpa only [Board,Fintype.card_sum,Fintype.card_fin] using Fintype.card_le_of_injective f t

end Rainbow.Stairs.Converse
