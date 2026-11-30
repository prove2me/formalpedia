-- Prove2me | Theorems.hex_ea.hex_7b.Thm_GlobalTheory_CompanionTheory_PRep_DerExact_isOpen_ker_derChar
-- name    : GlobalTheory.CompanionTheory.PRep.DerExact.isOpen_ker_derChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:20:06.201641+00:00
-- url     : https://prove2.me/theorems/ea7b8b21-3e6e-56fc-9a24-362924e7128b
-- title:
--   Der Exact: is Open ker der Char
-- statement:
--   The Der Exact construction uses the is Open ker der Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenKerDerChar.lean#L10-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenKerDerChar.lean#L10-L35

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_68.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFiniteSetCompactSubgroupStatement
import Definitions.hex_9e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenKerDerChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PRep GlobalTheory.CompanionTheory.PRep.DerExact

theorem GlobalTheory.CompanionTheory.PRep.DerExact.isOpen_ker_derChar (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (hψ : Continuous ψ) (N n : ℕ) :
    IsOpen ((derChar k ψ N n).ker : Set (derUnip k N n)) := by sorry
