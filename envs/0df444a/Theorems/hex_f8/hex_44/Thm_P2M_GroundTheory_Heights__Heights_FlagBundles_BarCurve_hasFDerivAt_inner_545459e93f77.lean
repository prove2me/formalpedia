-- Prove2me | Theorems.hex_f8.hex_44.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_hasFDerivAt_inner_545459e93f77
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_hasFDerivAt_inner_545459e93f77
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:15.603821+00:00
-- url     : https://prove2.me/theorems/f844cfb4-67a7-48d8-a76f-0c1f217b6d89
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve has FDeriv At inner 545459e93f77: P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve has FDeriv At inner 545459e93f77
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve has FDeriv At inner 545459e93f77 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve has FDeriv At inner 545459e93f77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L46-L55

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_hasFDerivAt_inner_545459e93f77 (z : Fin 1 → ℂ) (hz : normSqSum z < 1) :
    HasFDerivAt (fun w : Fin 1 → ℂ => (2⁻¹ * (1 - normSqSum w)⁻¹ : ℝ) • w 0)
      ((2⁻¹ * (1 - normSqSum z)⁻¹) • (ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℝ] ℂ) +
        ((2⁻¹ : ℝ) • ((-((1 - normSqSum z) ^ 2)⁻¹) • -dNormSqSum z)).smulRight (z 0)) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«BarCurve».«hasFDerivAt_inner» := P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_hasFDerivAt_inner_545459e93f77
