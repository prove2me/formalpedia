-- Prove2me | Theorems.hex_e5.hex_e7.Thm_GlobalTheory_CompanionTheory_HomTrace_sandwich_apply
-- name    : GlobalTheory.CompanionTheory.HomTrace.sandwich_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:03:03.438151+00:00
-- url     : https://prove2.me/theorems/e5e7b398-bd2e-517a-b0f2-388952994bce
-- title:
--   Hom Trace: sandwich apply
-- statement:
--   The Hom Trace construction uses the sandwich apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalOfHom.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalOfHom.lean#L38-L40

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_dc.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalOfHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HomTrace

theorem GlobalTheory.CompanionTheory.HomTrace.sandwich_apply {W H : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup H] [Module ℂ H] (a : H →ₗ[ℂ] H) (b : W →ₗ[ℂ] W) (f : W →ₗ[ℂ] H) :
    sandwich a b f = a ∘ₗ f ∘ₗ b := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.HomTrace.sandwich_apply
