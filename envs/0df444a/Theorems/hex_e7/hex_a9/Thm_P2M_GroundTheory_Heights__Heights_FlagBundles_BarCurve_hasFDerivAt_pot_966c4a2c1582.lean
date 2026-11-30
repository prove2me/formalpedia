-- Prove2me | Theorems.hex_e7.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_hasFDerivAt_pot_966c4a2c1582
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_hasFDerivAt_pot_966c4a2c1582
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:41:39.69962+00:00
-- url     : https://prove2.me/theorems/e7a95863-8b8a-414e-9fca-58a0fa4f9cae
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve has FDeriv At pot 966c4a2c1582: P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve has FDeriv At pot 966c4a2c1582
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve has FDeriv At pot 966c4a2c1582 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve has FDeriv At pot 966c4a2c1582 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L20-L24

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_4b.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBarCurveForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped ComplexConjugate Topology
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.BarCurve

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_hasFDerivAt_pot_966c4a2c1582 (u : Fin 1 → ℂ) (hu : normSqSum u < 1) :
    HasFDerivAt (fun v : Fin 1 → ℂ => ((-(1 / 2 * Real.log (1 - normSqSum v)) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (-((1 / 2 : ℝ) • ((1 - normSqSum u)⁻¹ • -dNormSqSum u)))) u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«BarCurve».«hasFDerivAt_pot» := P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_hasFDerivAt_pot_966c4a2c1582
