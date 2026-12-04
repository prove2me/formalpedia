-- Prove2me | Theorems.hex_fc.hex_fe.Thm_GlobalTheory_CobEdges_powerSeriesEvalTwoGroups_zero_zero
-- name    : GlobalTheory.CobEdges.powerSeriesEvalTwoGroups_zero_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:07:02.952773+00:00
-- url     : https://prove2.me/theorems/fcfe7f78-1748-555b-ba66-ef9871a4ab36
-- title:
--   Cob Edges: power Series Eval Two Groups zero zero
-- statement:
--   The Cob Edges construction uses the power Series Eval Two Groups zero zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L56-L64

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {R : Type} [CommRing R]
variable {d : ℕ} {τ : Type}

theorem GlobalTheory.CobEdges.powerSeriesEvalTwoGroups_zero_zero (c : MvPowerSeries (Fin d ⊕ Fin d) R) :
    at2 c (fun _ => (0 : MvPowerSeries τ R)) (fun _ => 0) = C (constantCoeff c) := by sorry
