-- Prove2me | Theorems.hex_f6.hex_ca.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTraceConst_openFiniteModel_zero
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_openFiniteModel_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:05.378265+00:00
-- url     : https://prove2.me/theorems/f6cab726-5b01-5b83-88ef-e35c24efe6cb
-- title:
--   The derived constant trace of a finite model in degree zero is the ordinary trace
-- statement:
--   For a finite model $(j,p)$ — an open immersion $j:U\to P$ followed by a finite morphism $p:P\to Y$ with $j\circ p$ flat and locally of finite presentation — and an abelian group $A$, the constant trace of the finite model (defined with $R^0p_*$) equals the comparison $R^0p_*\cong p_*$ at $j_!A_U$ followed by the finite constant trace $p_*j_!A_U\to A_Y$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The finite trace with supports commutes with base change”; no specific literature source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_openFiniteModel_zero {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (A : Ab.{1}) :
    (qfTraceConst (openFiniteModel j p)).app A =
      (higherDirectImageZeroIso p).hom.app ((shriek j).obj (const U A)) ≫
        openFiniteConstTrace j p A := by sorry
