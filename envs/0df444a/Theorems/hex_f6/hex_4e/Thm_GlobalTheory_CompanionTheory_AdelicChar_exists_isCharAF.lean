-- Prove2me | Theorems.hex_f6.hex_4e.Thm_GlobalTheory_CompanionTheory_AdelicChar_exists_isCharAF
-- name    : GlobalTheory.CompanionTheory.AdelicChar.exists_isCharAF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:05:39.853309+00:00
-- url     : https://prove2.me/theorems/f64e354d-7009-5b5c-9b76-d2a21ae636f7
-- title:
--   Adelic Char: exists is Char AF
-- statement:
--   The Adelic Char construction uses the exists is Char AF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/HermitianForms/ExistsIsCharAFOfStd.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/HermitianForms/ExistsIsCharAFOfStd.lean#L17-L19

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_04.hex_78.Def_Formalism_UnipotentAdelicQuotients_StdAdditiveCharExists
import Definitions.hex_90.hex_ef.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_BridgeStdAddChar
import Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_ExistsIsCharAFOfStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicChar

theorem GlobalTheory.CompanionTheory.AdelicChar.exists_isCharAF (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyReal F) :
    ∃ ψ, IsCharAF F ψ := by sorry
