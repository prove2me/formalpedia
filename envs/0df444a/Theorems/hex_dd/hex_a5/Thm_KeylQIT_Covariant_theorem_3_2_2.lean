-- Prove2me | Theorems.hex_dd.hex_a5.Thm_KeylQIT_Covariant_theorem_3_2_2
-- name    : KeylQIT.Covariant.theorem_3_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T14:31:37.872129+00:00
-- url     : https://prove2.me/theorems/dda591e7-5461-526e-8464-e82e76c980c0
-- title:
--   Theorem 3.2.2 (corrected: trailing V restored in the intertwining relation) — a covariant channel has a covariant Stinespring dilation
-- statement:
--   Let $G$ be an arbitrary group with finite-dimensional unitary representations $\pi_j:G\to\mathrm U(H_j)$, $j=1,2$, and let $T:B(H_1)\to B(H_2)$ be a channel (completely positive and unital, Heisenberg picture) which is $\pi_1,\pi_2$-covariant: $T[\pi_1(U)A\pi_1(U)^*]=\pi_2(U)T[A]\pi_2(U)^*$ for all $A\in B(H_1)$, $U\in G$. Then there are a finite-dimensional Hilbert space $K$, a unitary representation $\tilde\pi:G\to\mathrm U(K)$ and an operator $V:H_2\to H_1\otimes K$ with
--   $$V\pi_2(U)=\big(\pi_1(U)\otimes\tilde\pi(U)\big)V\quad\text{for all }U\in G\qquad\text{and}\qquad T(A)=V^*(A\otimes\mathbb 1)V\quad\text{for all }A\in B(H_1).$$
--
--   Differences from the source:
--   - correction: 'V π2(U) = π1(U) ⊗ π̃(U)' → V * π2(U) = (π1(U) ⊗ π̃(U)) * V for every U ∈ G; reason: the printed relation is ill-typed (left side an operator H2 → H1 ⊗ K, right side an operator on H1 ⊗ K); the trailing V is restored as in the book's own use of the theorem, (7.29) on p. 98: 'V πs(U) = πj(U) ⊗ π̃(U)V', and in (7.30): 'V_l πs(U) = πj(U) ⊗ πl(U)V_l'; typo, no case excluded
--   - reading: 'T(A) = V*A ⊗ 1V' → T(A) = V* (A ⊗ 1_K) V (IsStinespringDilation T V); reason: the only well-typed parse; it is the Stinespring form (2.15) the theorem refines
--   - encoding: a group G (no topology or finiteness) with finite-dimensional unitary representations πj : G → U(Hj); a finite dimensional unitary representation π̃ : G → U(K) → G : Type* with [Group G] (any universe); πj, π̃ monoid homomorphisms G →* Matrix.unitaryGroup n ℂ; K = ℂ^k for an existential finite type k; reason: a unitary representation is a group homomorphism into the unitary group; homomorphisms of groups into a group are exactly the monoid homomorphisms; G is arbitrary as in the book
--   - encoding: channel T (unital completely positive map in the Heisenberg picture, p. 20) → IsChannel T: T ⊗ Id_r positive on B(H1 ⊗ ℂ^r) for every r ∈ ℕ, and T(1) = 1; reason: Definition 2.3.1 and the standing convention 'channels are unital' (p. 20); same instances
--   - encoding: finite-dimensional Hilbert spaces H, H1, H2, K (p. 12: "we can choose H = C^d") → ℂ^n for a finite index type n (Fintype n); H ⊗ K = ℂ^(n × k); operators are matrices, A ⊗ B the Kronecker product, V* the conjugate transpose; the space K the theorem produces is an existential finite type; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n; same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 3.2.2, p. 33

import Mathlib
import Definitions.hex_88.hex_53.Def_KeylQIT_Channels_IsCompletelyPositive
import Definitions.hex_88.hex_f4.Def_KeylQIT_Channels_IsStinespringDilation
import Definitions.hex_20.hex_3b.Def_KeylQIT_Covariant_IsCovariant

open scoped Matrix Kronecker

namespace KeylQIT.Covariant

/-- **Theorem 3.2.2 (covariant Stinespring theorem)**, Keyl, *Fundamentals of Quantum Information
Theory*, arXiv:quant-ph/0202122v1, p. 33 (intertwining relation read with the trailing `V`, as in
(7.29)). Let `G` be an arbitrary group with finite-dimensional unitary representations
`π_j : G → U(H_j)` and `T : B(H₁) → B(H₂)` a `π₁, π₂`-covariant channel. Then there are a
finite-dimensional unitary representation `π̃ : G → U(K)` and an operator `V : H₂ → H₁ ⊗ K` with
`V π₂(U) = (π₁(U) ⊗ π̃(U)) V` for all `U ∈ G` and `T(A) = V* (A ⊗ 1) V` for all `A`. -/
theorem theorem_3_2_2 {G : Type*} [Group G] {n1 n2 : Type} [Fintype n1] [DecidableEq n1]
    [Fintype n2] [DecidableEq n2]
    (π1 : G →* Matrix.unitaryGroup n1 ℂ) (π2 : G →* Matrix.unitaryGroup n2 ℂ)
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (hT : KeylQIT.Channels.IsChannel T) (hcov : IsCovariant π1 π2 T) :
    ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (πt : G →* Matrix.unitaryGroup k ℂ)
      (V : Matrix (n1 × k) n2 ℂ),
      (∀ U : G, V * (π2 U : Matrix n2 n2 ℂ) =
        ((π1 U : Matrix n1 n1 ℂ) ⊗ₖ (πt U : Matrix k k ℂ)) * V) ∧
      KeylQIT.Channels.IsStinespringDilation T V := by sorry

end KeylQIT.Covariant
