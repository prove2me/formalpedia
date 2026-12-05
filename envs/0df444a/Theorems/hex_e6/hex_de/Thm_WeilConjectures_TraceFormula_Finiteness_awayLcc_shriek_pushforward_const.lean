-- Prove2me | Theorems.hex_e6.hex_de.Thm_WeilConjectures_TraceFormula_Finiteness_awayLcc_shriek_pushforward_const
-- name    : WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek_pushforward_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:26.183147+00:00
-- url     : https://prove2.me/theorems/e6ded524-dbcb-54ed-9ae1-9a690b4d78a1
-- title:
--   Generic constancy for all finite coefficient groups
-- statement:
--   Under the hypotheses of `exists_away_lcc_shriek_pushforward`, for every finite group $M$ killed by $n$, `AwayLcc` holds for $j_!p_*\underline M$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
set_option backward.isDefEq.respectTransparency.types false
variable (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
  (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [AlgebraicGeometry.Etale p]
  [AlgebraicGeometry.IsIntegral U'] (n : ℕ) (hn : IsUnit (n : A))
include hNF hRS K hn

theorem WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek_pushforward_const :
    ∀ (M : Ab.{1}), Finite (ToType M) → (∀ m : ToType M, n • m = 0) →
      AwayLcc ((midFunctor i0 p).obj M) := by sorry
