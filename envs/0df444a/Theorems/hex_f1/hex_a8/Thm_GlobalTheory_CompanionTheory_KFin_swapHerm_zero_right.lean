-- Prove2me | Theorems.hex_f1.hex_a8.Thm_GlobalTheory_CompanionTheory_KFin_swapHerm_zero_right
-- name    : GlobalTheory.CompanionTheory.KFin.swapHerm_zero_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:37:27.976827+00:00
-- url     : https://prove2.me/theorems/f1a86fcf-96e8-5fce-aa25-cb3c8b4fc33f
-- title:
--   KFin: swap Herm zero right
-- statement:
--   The KFin construction uses the swap Herm zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianSplitRankOne.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianSplitRankOne.lean#L15-L17

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_e1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianSplitRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {c : R →+* R} {h : V → V → R}

theorem GlobalTheory.CompanionTheory.KFin.swapHerm_zero_right (hH : IsHerm c h) (x : V) : h x 0 = 0 := by sorry
