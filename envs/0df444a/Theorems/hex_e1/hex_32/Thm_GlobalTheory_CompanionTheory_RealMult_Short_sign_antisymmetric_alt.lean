-- Prove2me | Theorems.hex_e1.hex_32.Thm_GlobalTheory_CompanionTheory_RealMult_Short_sign_antisymmetric_alt
-- name    : GlobalTheory.CompanionTheory.RealMult.Short.sign_antisymmetric_alt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:35:22.473445+00:00
-- url     : https://prove2.me/theorems/e1326533-1a20-432b-be8c-d7d53655cbe7
-- title:
--   Short: sign antisymmetric alt
-- statement:
--   The Short construction uses the sign antisymmetric alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignAntisymmetric.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignAntisymmetric.lean#L61-L66

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.Short
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (dot nsq)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealMult.Short.sign_antisymmetric_alt (a b : Fin n) : s0 b a = -s0 a b := by sorry
