-- Prove2me | Theorems.hex_e5.hex_73.Thm_GlobalTheory_CompanionTheory_SW_BaseTest_isOpen_unit
-- name    : GlobalTheory.CompanionTheory.SW.BaseTest.isOpen_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:01.127537+00:00
-- url     : https://prove2.me/theorems/e573490e-1239-5218-bd68-5225fd0f00f1
-- title:
--   Base Test: is Open unit
-- statement:
--   The Base Test construction uses the is Open unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceTestFunctions.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceTestFunctions.lean#L32-L43

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_55.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionExists
import Definitions.hex_90.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceTestFunctions
import Theorems.hex_f9.hex_80.Thm_GlobalTheory_CompanionTheory_SW_MassTest_isOpen_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BaseTest
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.CompanionTheory.SW.BaseTest.isOpen_unit (hcm : IsCMExt F E σ) (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R]
    (hloc : IsLocR R) (J : Matrix (Fin 1) (Fin 1) E) :
    IsOpen {X : Fin 1 → Fin 1 → R ⊗[F] E | IsUnit (gramR R σ J X).det} := by sorry
