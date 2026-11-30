-- Prove2me | Theorems.hex_e6.hex_b3.Thm_GlobalTheory_ThetaPar_norm_le_one_of_quad
-- name    : GlobalTheory.ThetaPar.norm_le_one_of_quad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:02:52.29351+00:00
-- url     : https://prove2.me/theorems/e6b38143-88e1-5a0b-9bb3-357b8f6b492b
-- title:
--   Theta Par: norm le one of quad
-- statement:
--   The Theta Par construction uses the norm le one of quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormSubAbscissaEqOneOfUnitDiscrIntegralChords.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormSubAbscissaEqOneOfUnitDiscrIntegralChords.lean#L17-L31

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubAbscissaEqOneOfUnitDiscrIntegralChords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaPar
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ThetaPar.norm_le_one_of_quad {a c m : ℂ_[p]} (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (h : ‖m ^ 2 + a * m - c‖ ≤ 1) : ‖m‖ ≤ 1 := by sorry
