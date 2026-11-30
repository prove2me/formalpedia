-- Prove2me | Theorems.hex_e3.hex_68.Thm_GlobalTheory_CompanionTheory_AdmGL_isClosed_range_blk
-- name    : GlobalTheory.CompanionTheory.AdmGL.isClosed_range_blk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:54:07.716504+00:00
-- url     : https://prove2.me/theorems/e368346d-d7d3-51f1-9392-659d311e385e
-- title:
--   Adm GL: is Closed range blk
-- statement:
--   The Adm GL construction uses the is Closed range blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSetOfDetLineEqZero.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSetOfDetLineEqZero.lean#L13-L14

import Mathlib
import Definitions.hex_b7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlkConjTranspose
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_ff.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSetOfDetLineEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmGL
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a n : ℕ}

theorem GlobalTheory.CompanionTheory.AdmGL.isClosed_range_blk (e : Fin a × ι ≃ Fin n) : IsClosed {g | blk e (unblk e g) = g} := by sorry
