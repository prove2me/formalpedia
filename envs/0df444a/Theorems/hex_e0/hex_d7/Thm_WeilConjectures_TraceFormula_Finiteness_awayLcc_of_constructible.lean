-- Prove2me | Theorems.hex_e0.hex_d7.Thm_WeilConjectures_TraceFormula_Finiteness_awayLcc_of_constructible
-- name    : WeilConjectures.TraceFormula.Finiteness.awayLcc_of_constructible
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:23.401467+00:00
-- url     : https://prove2.me/theorems/e0d79760-9e43-56e8-8f55-5c011f78e910
-- title:
--   Generic constancy of the higher direct images of the projective line
-- statement:
--   Assume `NormalizationFiniteHyp` and `RadicialSmoothHyp`. Let $K$ be perfect, $A$ a finitely generated $K$-domain and $F$ a constructible torsion sheaf on $\mathbb P^1_A$ with $nF=0$, $n$ invertible in $A$. Then `AwayLcc F`: there is $a\ne0$ with every $R^q\pi_*F$ finite locally constant over $D(a)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

theorem WeilConjectures.TraceFormula.Finiteness.awayLcc_of_constructible (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
    (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] {F : SmallEtaleAbelianSheaf (P1 A)}
    (hF : IsConstructibleTorsion F) (n : ℕ) (hn : IsUnit (n : A)) (hnF : n • 𝟙 F = 0) :
    AwayLcc F := by sorry
