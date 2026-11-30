-- Prove2me | Theorems.hex_ec.hex_13.Thm_GlobalTheory_CompanionTheory_KerFc_innerSmulRightR_apply
-- name    : GlobalTheory.CompanionTheory.KerFc.innerSmulRightR_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:03:35.444118+00:00
-- url     : https://prove2.me/theorems/ec130b18-0e4a-5a5f-81e6-0ade719af70b
-- title:
--   Ker Fc: inner Smul Right R apply
-- statement:
--   The Ker Fc construction uses the inner Smul Right R apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelAdjointSmooth.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelAdjointSmooth.lean#L28-L29

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_f6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelAdjointSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc

theorem GlobalTheory.CompanionTheory.KerFc.innerSmulRightR_apply {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (e x : V) :
    innerSmulRightR e x = (innerSL ℂ x).smulRight e := by sorry
