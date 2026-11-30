-- Prove2me | Theorems.hex_f4.hex_60.Thm_GlobalTheory_CompareInert_mem_Wfrac_iff
-- name    : GlobalTheory.CompareInert.mem_Wfrac_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:20:11.1129+00:00
-- url     : https://prove2.me/theorems/f460f661-45da-5144-b7b2-14d68aafc327
-- title:
--   Compare Inert: mem Wfrac iff
-- statement:
--   The Compare Inert construction uses the mem Wfrac iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralWOfMulEqOne.lean#L118-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralWOfMulEqOne.lean#L118-L130

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffRenameEquiv
import Definitions.hex_22.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralSubst
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeOfLiesOver
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWOfMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical
open GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CompareInert
open Formalism.MainNotions.GL3Theta
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompareInert.mem_Wfrac_iff {x : ℂ_[l]} : x ∈ product_zeroth_first_parts.Wfrac l ↔ InWf x := by sorry
