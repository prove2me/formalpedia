-- Prove2me | Theorems.hex_e3.hex_e3.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_exists_crt
-- name    : GlobalTheory.CompanionTheory.SW.HermDiagonal.exists_crt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:23:21.287844+00:00
-- url     : https://prove2.me/theorems/e3e3c57d-b024-583a-bc59-11d96e7c7265
-- title:
--   Herm Diagonal: exists crt
-- statement:
--   The Herm Diagonal construction uses the exists crt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L22-L29

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_b7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_QuadFiniteDimensional
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermDiagonal
open HeckeCharacterZeroLocus.SiegelWeilU Matrix
open scoped TensorProduct
variable {B : Type} [CommRing B]

theorem GlobalTheory.CompanionTheory.SW.HermDiagonal.exists_crt [Finite (MaximalSpectrum B)] (y : MaximalSpectrum B → B) :
    ∃ c : B, ∀ m : MaximalSpectrum B, c - y m ∈ m.asIdeal := by sorry
