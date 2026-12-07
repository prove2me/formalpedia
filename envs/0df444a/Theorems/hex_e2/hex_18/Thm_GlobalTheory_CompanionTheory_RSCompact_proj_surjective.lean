-- Prove2me | Theorems.hex_e2.hex_18.Thm_GlobalTheory_CompanionTheory_RSCompact_proj_surjective
-- name    : GlobalTheory.CompanionTheory.RSCompact.proj_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:14.374337+00:00
-- url     : https://prove2.me/theorems/e218b907-f834-59a9-9454-a4b725868fc8
-- title:
--   RSCompact: proj surjective
-- statement:
--   The RSCompact construction uses the proj surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicThird.lean#L63-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicThird.lean#L63-L82

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_09.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThird
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul
import Theorems.hex_9a.hex_22.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_proj_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Ad3 Ad3.R
open GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact finAt_mul infAt_mul finAt_one infAt_one)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSCompact

theorem GlobalTheory.CompanionTheory.RSCompact.proj_surjective (hL : ∀ (v : Pl) (x : GL (Fin 2) (Qv v)), ∃ h, IsLoc2 v x h)
    (S : Finset Pl) : Function.Surjective (proj S) := by sorry
