-- Prove2me | Theorems.hex_fb.hex_dd.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_isUnit_of_forall_notMem
-- name    : GlobalTheory.CompanionTheory.SW.HermDiagonal.isUnit_of_forall_notMem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:23:23.130662+00:00
-- url     : https://prove2.me/theorems/fbddc784-7635-5fc4-b302-dd2d9ee00505
-- title:
--   Herm Diagonal: is Unit of forall not Mem
-- statement:
--   The Herm Diagonal construction uses the is Unit of forall not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L17-L20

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

theorem GlobalTheory.CompanionTheory.SW.HermDiagonal.isUnit_of_forall_notMem {a : B} (h : ∀ m : MaximalSpectrum B, a ∉ m.asIdeal) : IsUnit a := by sorry
