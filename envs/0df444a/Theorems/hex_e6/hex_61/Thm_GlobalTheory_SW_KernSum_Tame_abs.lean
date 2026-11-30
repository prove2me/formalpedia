-- Prove2me | Theorems.hex_e6.hex_61.Thm_GlobalTheory_SW_KernSum_Tame_abs
-- name    : GlobalTheory.SW.KernSum.Tame.abs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:44:57.8994+00:00
-- url     : https://prove2.me/theorems/e6618d94-8ce3-5a1c-8ddb-8dd1fd095b1d
-- title:
--   Tame: abs
-- statement:
--   The Tame construction uses the abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L38-L43

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Real Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSum
variable {ι : Type} {a : ι → ℝ}

theorem GlobalTheory.SW.KernSum.Tame.abs (ha : ∀ i, 0 ≤ a i) {x : ι → ℝ} (hx : Tame a x) (hy : Tame a fun i => -x i) :
    Tame a fun i => |x i| := by sorry
