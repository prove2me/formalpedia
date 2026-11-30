-- Prove2me | Theorems.hex_ee.hex_5f.Thm_GlobalTheory_CompanionTheory_PresRho_LowMeet_lowPart_eq
-- name    : GlobalTheory.CompanionTheory.PresRho.LowMeet.lowPart_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:06:28.401385+00:00
-- url     : https://prove2.me/theorems/ee5ff828-3ae6-5fdf-95a6-07d626d62bcf
-- title:
--   Low Meet: low Part eq
-- statement:
--   The Low Meet construction uses the low Part eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowSpanInfIdealLeSquareSpan.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowSpanInfIdealLeSquareSpan.lean#L15-L21

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_27.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowSpanInfIdealLeSquareSpan
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho GlobalTheory.CompanionTheory.PresRho.LowMeet
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.LowMeet.lowPart_eq {m : Fin n × Fin n →₀ ℕ} (hm : LowExp m) : lowPart m = m := by sorry
