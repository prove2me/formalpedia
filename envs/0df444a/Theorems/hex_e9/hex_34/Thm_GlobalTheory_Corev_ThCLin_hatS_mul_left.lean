-- Prove2me | Theorems.hex_e9.hex_34.Thm_GlobalTheory_Corev_ThCLin_hatS_mul_left
-- name    : GlobalTheory.Corev.ThCLin.hatS_mul_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:20:58.460396+00:00
-- url     : https://prove2.me/theorems/e934c3b7-5be8-540d-ad05-e7404f251026
-- title:
--   Th CLin: hat S mul left
-- statement:
--   The Th CLin construction uses the hat S mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ClassicalThetaOfDatumSmulMove.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ClassicalThetaOfDatumSmulMove.lean#L9-L13

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_df.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ClassicalThetaOfDatumSmulMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Corev GlobalTheory.Corev.ThCLin
open Formalism.L2.Ker Formalism.L2.Th1.H

theorem GlobalTheory.Corev.ThCLin.hatS_mul_left {V : Type} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (vol : ℝ) (SA : Finset V)
    (Φ : V → ℂ) (p : ℂ) (y : V) :
    hatS H vol SA (fun s => p * Φ s) y = p * hatS H vol SA Φ y := by sorry
