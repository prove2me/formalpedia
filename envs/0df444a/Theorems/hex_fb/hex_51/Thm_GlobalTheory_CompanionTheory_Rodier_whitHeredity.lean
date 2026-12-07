-- Prove2me | Theorems.hex_fb.hex_51.Thm_GlobalTheory_CompanionTheory_Rodier_whitHeredity
-- name    : GlobalTheory.CompanionTheory.Rodier.whitHeredity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:15:26.76335+00:00
-- url     : https://prove2.me/theorems/fb51092a-97b4-5477-9610-714f160c93b3
-- title:
--   Rodier: whit Heredity
-- statement:
--   The Rodier construction uses the whit Heredity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerHeredity.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerHeredity.lean#L13-L40

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_6c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetTensorProductEquivStatement
import Definitions.hex_a8.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionOpenCellModuloWhittakerStatement
import Definitions.hex_9a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellJacquetMapSurjectiveWhittakerStatement
import Definitions.hex_fb.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier

theorem GlobalTheory.CompanionTheory.Rodier.whitHeredity : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    WhitHeredity k := by sorry
