-- Prove2me | Theorems.hex_f9.hex_9a.Thm_GroundTheory_Arith_Modular_scale_homog
-- name    : GroundTheory.Arith.Modular.scale_homog
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:38:36.204219+00:00
-- url     : https://prove2.me/theorems/f99a599e-585d-4746-87fa-6ef405775c82
-- title:
--   Modular: scale homog
-- statement:
--   The Modular construction uses the scale homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassProj.lean#L125-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassProj.lean#L125-L136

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
variable {R : Type u} [CommRing R] {σ : Type*} {Q : Type*} [CommRing Q] (π : MvPolynomial σ R →+* Q)
  (i : σ)

theorem GroundTheory.Arith.Modular.scale_homog {m : ℕ} {a : MvPolynomial σ R} (ha : a.IsHomogeneous m) :
    scale π i a * algebraMap Q (Localization.Away (π (MvPolynomial.X i))) (π (MvPolynomial.X i) ^ m) =
      algebraMap Q _ (π a) := by sorry
