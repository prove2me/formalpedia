-- Prove2me | Theorems.hex_df.hex_90.Thm_GlobalTheory_Chamber_tendsto_epsOfC_smul
-- name    : GlobalTheory.Chamber.tendsto_epsOfC_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:43:00.301207+00:00
-- url     : https://prove2.me/theorems/df909e39-86b2-432e-81f5-e2193cde0542
-- title:
--   Chamber: tendsto eps Of C smul
-- statement:
--   The Chamber construction uses the tendsto eps Of C smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GammaIntegralAlternatingSum.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GammaIntegralAlternatingSum.lean#L22-L30

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_55.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormulaStatement
import Definitions.hex_06.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupportStatement
import Definitions.hex_dc.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber

theorem GlobalTheory.Chamber.tendsto_epsOfC_smul {k : ℕ} (s : Finset (SV k)) (b : SV k → A0 k) (l m : A0 k)
    (h : ∀ u ∈ s, ⟪l, b u⟫_ℝ ≠ 0) :
    Tendsto (fun t : ℝ => epsOfC s b l (t • m)) (𝓝 0) (𝓝 (epsOf s b l)) := by sorry
