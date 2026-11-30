-- Prove2me | Theorems.hex_f5.hex_2e.Thm_GlobalTheory_CompanionTheory_HomTrace_finiteDimensional_of_hom
-- name    : GlobalTheory.CompanionTheory.HomTrace.finiteDimensional_of_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:23:16.474896+00:00
-- url     : https://prove2.me/theorems/f52e1bcd-7db0-4614-809d-754650a5395f
-- title:
--   Hom Trace: finite Dimensional of hom
-- statement:
--   The Hom Trace construction uses the finite Dimensional of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalOfHom.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalOfHom.lean#L8-L29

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

theorem GlobalTheory.CompanionTheory.HomTrace.finiteDimensional_of_hom (W H : Type) [AddCommGroup W] [Module ℂ W]
    [AddCommGroup H] [Module ℂ H] [Nontrivial W] [FiniteDimensional ℂ (W →ₗ[ℂ] H)] :
    FiniteDimensional ℂ H := by sorry
