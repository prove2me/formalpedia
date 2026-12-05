-- Prove2me | Theorems.hex_e3.hex_6c.Thm_WeilConjectures_TraceFormula_Finiteness_descLcc_step
-- name    : WeilConjectures.TraceFormula.Finiteness.descLcc_step
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:25.825549+00:00
-- url     : https://prove2.me/theorems/e36c66ca-aea5-5dd7-bf9f-f70879fc3435
-- title:
--   Descending induction for generic constancy
-- statement:
--   Under the same hypotheses, `DescLcc i0 n (m+1)` implies `DescLcc i0 n m`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_81.Def_WeilConjectures_TraceFormula_FinitenessDevissageMain

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek WeilConjectures.HigherDirectImage.Sp
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  (n : ℕ)
variable [IsDomain A] [IsIntegrallyClosed A]
variable (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]
  [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] (hn : IsUnit (n : A))
set_option maxHeartbeats 6400000
include hNF hRS K hn

theorem WeilConjectures.TraceFormula.Finiteness.descLcc_step (m : ℕ) (h : DescLcc i0 n (m + 1)) : DescLcc i0 n m := by sorry
