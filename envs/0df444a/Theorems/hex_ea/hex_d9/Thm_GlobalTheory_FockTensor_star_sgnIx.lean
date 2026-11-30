-- Prove2me | Theorems.hex_ea.hex_d9.Thm_GlobalTheory_FockTensor_star_sgnIx
-- name    : GlobalTheory.FockTensor.star_sgnIx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:55:01.861648+00:00
-- url     : https://prove2.me/theorems/ead91530-6990-4d75-85a9-ae874b143f31
-- title:
--   Fock Tensor: star sgn Ix
-- statement:
--   The Fock Tensor construction uses the star sgn Ix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SameBlockOfPosC.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SameBlockOfPosC.lean#L15-L16

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockTensor
open Formalism.BasicNotions.TH Matrix

theorem GlobalTheory.FockTensor.star_sgnIx {p q : ℕ} (a : Ix p q) : star (sgnIx a) = sgnIx a := by sorry
