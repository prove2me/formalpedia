-- Prove2me | Theorems.hex_f1.hex_89.Thm_GlobalTheory_CompanionTheory_BZMir_exPhiMinus
-- name    : GlobalTheory.CompanionTheory.BZMir.exPhiMinus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:41:02.35938+00:00
-- url     : https://prove2.me/theorems/f1897e79-f878-59ff-abf5-5f6410c9688c
-- title:
--   BZMir: ex Phi Minus
-- statement:
--   The BZMir construction uses the ex Phi Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPhiMinusExact.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPhiMinusExact.lean#L12-L19

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_ac.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetExactSmoothStatement
import Definitions.hex_49.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFiltrationExhaustiveStatement
import Definitions.hex_da.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaOpenMirabolicStatement
import Definitions.hex_22.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCharacterEqStatement
import Definitions.hex_98.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMir

theorem GlobalTheory.CompanionTheory.BZMir.exPhiMinus (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    GlobalTheory.BZMir.Fun.ExPhiMinus k := by sorry
