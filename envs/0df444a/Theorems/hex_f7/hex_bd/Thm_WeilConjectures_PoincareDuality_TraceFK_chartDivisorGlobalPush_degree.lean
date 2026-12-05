-- Prove2me | Theorems.hex_f7.hex_bd.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorGlobalPush_degree
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartDivisorGlobalPush_degree
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:26:43.729589+00:00
-- url     : https://prove2.me/theorems/f7bdb31f-3c68-5103-b822-34e51d16dd0c
-- title:
--   Pushforward of divisors preserves degree
-- statement:
--   Here $f:X\to Y$ is a finite morphism of smooth curves over $k$ with structure maps $c_X$, $c_Y$; `Dq c` is the sheaf of divisors on the $k$-points, and `d` an affine integral chart of $Y$. For $X$, $Y$ proper, the pushforward of a divisor has the same degree.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_e7.hex_06.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegreeHeavy
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)
  [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY]
set_option backward.isDefEq.respectTransparency.types false
include hf

theorem WeilConjectures.PoincareDuality.TraceFK.chartDivisorGlobalPush_degree [IsProper cX] [IsProper cY]
    (z : ToType ((Dq cX).obj.obj (op (termObj X)))) :
    let : CompactSpace X := compactSpace_of_isProper cX
    let : CompactSpace Y := compactSpace_of_isProper cY
    let : Algebra k X.functionField := ffAlg cX
    let : Algebra k Y.functionField := ffAlg cY
    AlgebraicCurve.Divisor.degree (divisorEquiv cY (chartDivisorGlobalPush f cX cY hf z)) =
      AlgebraicCurve.Divisor.degree (divisorEquiv cX z) := by sorry
