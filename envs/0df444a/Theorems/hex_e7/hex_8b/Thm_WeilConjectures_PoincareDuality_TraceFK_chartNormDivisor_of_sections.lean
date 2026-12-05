-- Prove2me | Theorems.hex_e7.hex_8b.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormDivisor_of_sections
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNormDivisor_of_sections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:50:28.284243+00:00
-- url     : https://prove2.me/theorems/e78baf6f-8f8a-5294-bdcf-bae431708983
-- title:
--   Norms and divisors commute, checked on sections
-- statement:
--   Here $f:X\to Y$ is a finite morphism of smooth curves over $k$ with structure maps $c_X$, $c_Y$, and `Dq c` the sheaf of divisors on the $k$-points. If, on every chart and at every point, the pushforward of the divisor of $s$ is the divisor of the norm of $s$, then the pushforward of divisors composed with the divisor map equals the divisor map composed with the norm.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_52.hex_7e.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy2
import Mathlib
import Definitions.hex_69.hex_19.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGeneric

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [IsDominant f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)
  [IsFinite (Spec.map (chartFunctionFieldMap f))] [Flat (Spec.map (chartFunctionFieldMap f))]
set_option backward.isDefEq.respectTransparency.types false
include hf

theorem WeilConjectures.PoincareDuality.TraceFK.chartNormDivisor_of_sections
    (h : ∀ (d : ChartData Y)
      (s : ToType (((smallEtalePushforward f).obj (Gpush X)).obj.obj (op d.obj)))
      (y : (etalePt (kPts cY)).obj d.obj),
      Cech.val ((chartDivisorPush f cX cY hf).hom.app (op d.obj)
        ((divMap cX).hom.app (op ((smallEtaleBaseChange f).obj d.obj)) s)) y =
      Cech.val ((divMap cY).hom.app (op d.obj) ((chartNormGeneric f).hom.app (op d.obj) s)) y) :
    (smallEtalePushforward f).map (divMap cX) ≫ chartDivisorPush f cX cY hf =
      chartNormGeneric f ≫ divMap cY := by sorry
