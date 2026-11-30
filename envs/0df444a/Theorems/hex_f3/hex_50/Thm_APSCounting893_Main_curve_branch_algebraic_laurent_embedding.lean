-- Prove2me | Theorems.hex_f3.hex_50.Thm_APSCounting893_Main_curve_branch_algebraic_laurent_embedding
-- name    : APSCounting893.Main.curve_branch_algebraic_laurent_embedding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:30:04.681402+00:00
-- url     : https://prove2.me/theorems/f350d774-236a-5172-8ceb-ff11f2940a9f
-- title:
--   A characteristic-unrestricted curve branch in the actual algebraic Laurent closure
-- statement:
--   Let K be an algebraically closed field of arbitrary characteristic, let B be a finitely generated integral K-algebra of Krull dimension one, and let $\pi:B\to K$ be a K-rational point. Let M be a field containing B injectively and algebraic over B, with compatible K-algebra structures. Fix any of the extended Laurent valuation/residue models D on the actual field $\Omega=\overline{K((t))}$.
--
--   There exist a finite injective K-algebra map $g:K[T]\to B$ and an injective field homomorphism $\rho:M\to\Omega$ such that
--   $$
--   \pi(g(T))=0,\qquad \rho(g(T))=t,
--   $$
--   rho fixes the actual coefficient embedding of K, and every $b\in B$ satisfies
--   $$
--   \rho(b)\in\mathcal O_D,\qquad
--   \operatorname{res}_D(\rho(b))=\pi(b).
--   $$
--   The membership and residue assertions retain an explicit representative in the valuation ring.
--
--   No separability or characteristic-zero assumption is made, and no finite Puiseux ramification denominator is required. Elements of M outside the curve coordinate algebra B may have poles. This provides the curve-branch lifting step for characteristic-unrestricted APS residue specialization.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 3.11 and its curve/valuation argument, printed p. 13; Remark 6.7, printed p. 27, normalization of curves and extension of valuations on the actual algebraic Laurent closure, including inseparable extensions. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the characteristic-unrestricted algebraic curve-branch lifting step, using the independently proved finite-flat valued-ring lifting theorem.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.curve_branch_algebraic_laurent_embedding
    (K : Type) [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) (B M : Type) [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    (hDimension : ringKrullDim B=1)
    [Field M] [Algebra K M] [Algebra B M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M] (point : B →ₐ[K] K) :
    ∃ (g : Polynomial K →ₐ[K] B)
      (ρ : M →+* AlgebraicLaurentField K),
      Function.Injective g ∧ g.Finite ∧ point (g Polynomial.X)=0 ∧
      Function.Injective ρ ∧
      (∀ c : K,ρ (algebraMap K M c)=LaurentValuationData.constantEmbedding K c) ∧
      ρ (algebraMap B M (g Polynomial.X))=D.parameter.val ∧
      ∀ b : B,∃ x : D.ring,x.val=ρ (algebraMap B M b) ∧ D.residue x=point b := by sorry
