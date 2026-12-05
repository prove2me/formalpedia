-- Prove2me | Theorems.hex_e0.hex_86.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_proj
-- name    : WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_proj
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:51.38783+00:00
-- url     : https://prove2.me/theorems/e0867e88-ef0e-5eb2-82b9-bb2ed9ec1c4b
-- title:
--   Cohomology of $j_!F$ on a projective scheme vanishes above twice $\dim U$
-- statement:
--   Let $K$ be algebraically closed, $j:U\to P$ an open immersion with $P$ proper over $K$ and closed in some $\mathbb P^{N_0}_K$, $\dim U\le d$, $\ell\ne\operatorname{char}K$ (universe $0$). For every $F$ on $U_{ét}$ killed by $\ell^N$, $H^r(P,j_!F)=0$ for $r>2d$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 92.2 (tag 095U): $R^qf_*F=0$ for $q>2n$ when $f$ is proper with fibres of dimension $\le n$ and $F$ torsion, p. 187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.HenselPair
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
open WeilConjectures.Etale.P1BaseChange
open WeilConjectures.TraceFormula
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_proj {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [IsProper g] {N0 : ℕ}
    (a : P ⟶ Proj.PS K N0) [IsClosedImmersion a] (d : ℕ) (hd : topologicalKrullDim U ≤ d)
    (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf U) (N : ℕ)
    (hN : (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by sorry
