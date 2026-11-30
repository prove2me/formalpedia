-- Prove2me | Theorems.hex_ee.hex_3a.Thm_GlobalTheory_CompanionTheory_PresRho_adL_sub
-- name    : GlobalTheory.CompanionTheory.PresRho.adL_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:33.026876+00:00
-- url     : https://prove2.me/theorems/ee3ad202-5f67-54f1-a458-bfb7c0fc2cc1
-- title:
--   Pres Rho: ad L sub
-- statement:
--   The Pres Rho construction uses the ad L sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleLoweringPowMemIdeal.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleLoweringPowMemIdeal.lean#L17-L18

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_46.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleLoweringPowMemIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.adL_sub (F u v : U n) : adL F (u - v) = adL F u - adL F v := by sorry
