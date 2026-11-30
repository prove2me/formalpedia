-- Prove2me | Theorems.hex_e1.hex_5b.Thm_GlobalTheory_DeformZeros_cc_subst
-- name    : GlobalTheory.DeformZeros.cc_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:58:58.554015+00:00
-- url     : https://prove2.me/theorems/e15b4280-bad7-47fc-bc9b-54ec76a68ec6
-- title:
--   Deform Zeros: cc subst
-- statement:
--   The Deform Zeros construction uses the cc subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeformMultipleZerosLinearFamily.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeformMultipleZerosLinearFamily.lean#L40-L42

import Mathlib
import Definitions.hex_e2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NewtonPowerSeriesSurjectiveLinearizationSolutionStatement
import Definitions.hex_dc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrderStatement
import Definitions.hex_dd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeformMultipleZerosLinearFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option linter.deprecated false
open GlobalTheory GlobalTheory.DeformZeros
variable {k J I : Type} [Field k] [Fintype J] [Fintype I]

theorem GlobalTheory.DeformZeros.cc_subst (φ a : PowerSeries k) (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (φ.subst a : PowerSeries k) = PowerSeries.constantCoeff φ := by sorry
