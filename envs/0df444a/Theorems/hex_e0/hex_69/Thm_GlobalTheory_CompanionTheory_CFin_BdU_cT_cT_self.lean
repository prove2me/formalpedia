-- Prove2me | Theorems.hex_e0.hex_69.Thm_GlobalTheory_CompanionTheory_CFin_BdU_cT_cT_self
-- name    : GlobalTheory.CompanionTheory.CFin.BdU.cT_cT_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:20:19.685999+00:00
-- url     : https://prove2.me/theorems/e069b82a-1f57-5358-b1ab-1f71853a7e3c
-- title:
--   Bd U: c T c T self
-- statement:
--   The Bd U construction uses the c T c T self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameStabilizerFlagConverse.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameStabilizerFlagConverse.lean#L19-L22

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_9d.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameStabilizerFlagConverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.BdU

theorem GlobalTheory.CompanionTheory.CFin.BdU.cT_cT_self {L : Type} [CommRing L] (s : L →+* L) (hs : ∀ x, s (s x) = x) {a b : Type}
    (M : Matrix a b L) : cT s (cT s M) = M := by sorry
