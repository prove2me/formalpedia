-- Prove2me | Theorems.hex_e1.hex_0e.Thm_UpperTheory_TP_RP_inv_fact_choose
-- name    : UpperTheory.TP.RP.inv_fact_choose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:54:18.300433+00:00
-- url     : https://prove2.me/theorems/e10e76fa-e1b8-5692-9f07-c791497d89b3
-- title:
--   RP: inv fact choose
-- statement:
--   The RP construction uses the inv fact choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L18-L27

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b4.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_LinDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.RealLift
open UpperTheory UpperTheory.TP UpperTheory.TP.RP

theorem UpperTheory.TP.RP.inv_fact_choose (i j : ℕ) :
    ((i + j).factorial : ℂ)⁻¹ * ((i + j).choose i : ℂ) = (i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹ := by sorry
