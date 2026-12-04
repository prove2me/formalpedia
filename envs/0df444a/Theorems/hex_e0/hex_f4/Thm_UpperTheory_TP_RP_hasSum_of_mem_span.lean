-- Prove2me | Theorems.hex_e0.hex_f4.Thm_UpperTheory_TP_RP_hasSum_of_mem_span
-- name    : UpperTheory.TP.RP.hasSum_of_mem_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:09:57.495493+00:00
-- url     : https://prove2.me/theorems/e0f4f8ec-9a44-55e2-a353-f0ca1051aaae
-- title:
--   RP: has Sum of mem span
-- statement:
--   The RP construction uses the has Sum of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L60-L68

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

theorem UpperTheory.TP.RP.hasSum_of_mem_span {M : Type} [AddCommGroup M] [Module ℂ M] (S : Set (Module.Dual ℂ M)) (w : ℕ → M) (u : M)
    (a : ℕ → ℂ) (hS : ∀ f ∈ S, HasSum (fun n => a n * f (w n)) (f u)) :
    ∀ f ∈ Submodule.span ℂ S, HasSum (fun n => a n * f (w n)) (f u) := by sorry
