import Rainbow.Combine
import Rainbow.LowerB2

open Finset
namespace Rainbow.Overlay
variable {A B : Type*} [Fintype A] [Fintype B] {G : A → A → Prop} {H : B → B → Prop}
  {p q k n r M N L : ℕ}

theorem last_failure (hp : 1 ≤ p) (pos : 1 ≤ M)
    (least : IsLeast {i | Graph.Universal univ G p i} M) :
    Failure G p (M-1) := by
  by_contra no
  have h : M ≤ M-1 := least.2 (by
    intro n hn w ws
    by_cases h : M ≤ n
    · exact least.1 n h w ws
    have e : n = M-1 := by omega
    subst n
    by_contra z
    exact no ⟨w,ws,any_budget hp w ws,fun c mt => by
      by_contra bad
      exact z ⟨c,mt.1,mt.2,bad⟩⟩)
  omega

theorem absorb (hp : 1 ≤ p) (hq : 1 ≤ q) (fit : p+q ≤ k+1)
    (pos : 1 ≤ M) (least : IsLeast {i | Graph.Universal univ G p i} M)
    (up : Graph.Universal univ G k N)
    (win : Damage.Window H L q (M-1)) (lo : q ≤ M-1)
    (pay : 4*L*(r+(Fintype.card A)^2)*(Fintype.card B+1)^2*(M-1)^2 ≤ q^3)
    (cut : 2*L*Fintype.card A*(M-1) ≤ q^2) :
    Failure (union G (Damage.many H r)) k (M-1) ∧
    ∃ T : ℕ, IsLeast {i | Graph.Universal univ (union G (Damage.many H r)) k i} T ∧
      M ≤ T ∧ T ≤ N ∧ ∀ Z, Graph.Universal univ (Damage.many H r) k Z → T ≤ Z := by
  obtain ⟨e,s,_,h⟩ := Damage.held win hq lo pay cut
  have stock : Stock (Damage.many H r) q (M-1) (Fintype.card A) ((Fintype.card A)^2) :=
    ⟨e,s,fun c mt => h c mt r _ (le_refl _)⟩
  have fail := glue hp hq fit (last_failure hp pos least) stock
  obtain ⟨T,l,a,b⟩ := finish fail (left_tail _ up)
  exact ⟨fail,T,l,by omega,b,fun _ z => l.2 (right_tail _ z)⟩

end Rainbow.Overlay
