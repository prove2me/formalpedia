-- Prove2me | Theorems.hex_e8.hex_b2.Thm_GroundTheory_Arith_Modular_Weierstrass_scale_eq_zero_of_mem
-- name    : GroundTheory.Arith.Modular.Weierstrass.scale_eq_zero_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:09:08.74283+00:00
-- url     : https://prove2.me/theorems/e8b2da1a-0d13-4684-8967-4e65748a07e9
-- title:
--   Weierstrass: scale eq zero of mem
-- statement:
--   The Weierstrass construction uses the scale eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassProj.lean#L218-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassProj.lean#L218-L227

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry DirectSum
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
attribute [local instance] MvPolynomial.gradedAlgebra
open GroundTheory.Arith.Modular.Weierstrass
open MvPolynomial HomogeneousLocalization
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Modular.Weierstrass.scale_eq_zero_of_mem {j : Fin 3} : scale (π W) j W.toProjective.polynomial = 0 := by sorry
