-- Prove2me | Theorems.hex_f5.hex_88.Thm_WeilConjectures_Etale_exists_isPerfPair_hrat_of_perfect_finite_level_pairings
-- name    : WeilConjectures.Etale.exists_isPerfPair_hrat_of_perfect_finite_level_pairings
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-26T06:12:11.39892+00:00
-- url     : https://prove2.me/theorems/f58846d9-bcdb-56df-9e50-b3ee8aeab20a
-- title:
--   Perfect pairings on $H^*(X,\mathbb Z/\ell^{\nu+1})$ with values in $\mathbb Q_\ell/\mathbb Z_\ell$ give perfect pairings $H^i(X,\mathbb Q_\ell)\times H^{N-i}(X,\mathbb Q_\ell)\to\mathbb Q_\ell$
-- statement:
--   Let $\ell$ be a prime, $X$ a scheme, $g\colon X\to X$ an endomorphism, and $N,q$ natural numbers. Write $H^i_\nu=H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})$, with the reduction maps $\rho\colon H^i_{\nu+1}\to H^i_\nu$ and the pullbacks $g^*$, and
--   $$H^i(X,\mathbb Q_\ell)=\mathbb Q_\ell\otimes_{\mathbb Z_\ell}\varprojlim_\nu H^i_\nu .$$
--
--   Assume that a perfect model of $X$ in degrees $\le N$, compatible with $g$, is given (see `WeilConjectures_TraceFormula_PerfectModel`; in particular $H^i_\nu=0$ for $i>N$), and that additive pairings
--   $$\langle\cdot,\cdot\rangle_{\nu,i}\colon H^i_\nu\times H^{N-i}_\nu\to\mathbb Q_\ell/\mathbb Z_\ell\qquad(\nu,i\in\mathbb N)$$
--   are given such that, for all $\nu$ and all $i\le N$:
--
--   1. the map $y\mapsto\langle\cdot,y\rangle_{\nu,i}$ is a bijection from $H^{N-i}_\nu$ onto $\operatorname{Hom}(H^i_\nu,\mathbb Q_\ell/\mathbb Z_\ell)$;
--   2. $\langle\rho x,\rho y\rangle_{\nu,i}=\ell\,\langle x,y\rangle_{\nu+1,i}$ for $x\in H^i_{\nu+1}$, $y\in H^{N-i}_{\nu+1}$;
--   3. $\langle g^*x,g^*y\rangle_{\nu,i}=q\,\langle x,y\rangle_{\nu,i}$ for $x\in H^i_\nu$, $y\in H^{N-i}_\nu$.
--
--   Then there exist $\mathbb Q_\ell$-bilinear pairings
--   $$\langle\cdot,\cdot\rangle_i\colon H^i(X,\mathbb Q_\ell)\times H^{N-i}(X,\mathbb Q_\ell)\to\mathbb Q_\ell\qquad(i\in\mathbb N)$$
--   such that, for every $i\le N$, the pairing $\langle\cdot,\cdot\rangle_i$ is perfect and
--   $$\langle g^*x,g^*y\rangle_i=q\,\langle x,y\rangle_i .$$
--
--   This is the passage from Poincaré duality with torsion coefficients to Poincaré duality with $\mathbb Q_\ell$-coefficients. Applied with $N=2n$, $g$ the Frobenius and $q$ replaced by $q^n$, it gives the duality clause of the Weil cohomology package.
--
--   **Formalization Note.** $X$ lives in `Scheme.{0}`. The difference $N-i$ is the truncated subtraction of natural numbers; the pairings are indexed by all $i$ but constrained only for $i\le N$. Perfectness is Mathlib's `LinearMap.IsPerfPair`. The perfect model is given as data, and the resulting pairings are asserted to exist, not specified.
-- source:
--   E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Ergebnisse der Mathematik (3) 13, Springer, 1988, Chapter II, §1, Proposition 1.17 and the paragraph before it, p. 149 (the pairing over $\mathbb Z_\ell$ obtained by passing to limits has torsion kernel and cokernel; the pairing with $\mathbb Q_\ell$-coefficients is nondegenerate); P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.11, pp. 96–97 (passage to the limit). The finite-level pairings assumed here are those of the duality theorem with coefficients $\mathbb Z/n$: SGA 4½, « Arcata », VI, Théorème 3.1, p. 71. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory AlgebraicGeometry TensorProduct
open WeilConjectures.Etale WeilConjectures.TraceFormula
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.Etale.exists_isPerfPair_hrat_of_perfect_finite_level_pairings {X : Scheme.{0}} (g : X ⟶ X) (N : ℕ) (M : PerfectModel ℓ X g N) (q : ℕ)
    (pairQ : ∀ ν i, Hfin ℓ X ν i →+ Hfin ℓ X ν (N - i) →+ QlZl ℓ)
    (hperf : ∀ ν i, i ≤ N → Function.Bijective (fun y ↦ (pairQ ν i).flip y))
    (hlev : ∀ ν i, i ≤ N → ∀ x y,
      pairQ ν i (redH ℓ X ν i x) (redH ℓ X ν (N - i) y) = ℓ • pairQ (ν + 1) i x y)
    (hfr : ∀ ν i, i ≤ N → ∀ x y,
      pairQ ν i (pullbackFin ℓ g ν i x) (pullbackFin ℓ g ν (N - i) y) = q • pairQ ν i x y) :
    ∃ pair : ∀ i, Hrat ℓ X i →ₗ[ℚ_[ℓ]] Hrat ℓ X (N - i) →ₗ[ℚ_[ℓ]] ℚ_[ℓ],
      (∀ i ≤ N, (pair i).IsPerfPair) ∧
      ∀ i ≤ N, ∀ x y, pair i (pullbackRat ℓ g i x) (pullbackRat ℓ g (N - i) y) =
        (q : ℚ_[ℓ]) * pair i x y := by sorry
