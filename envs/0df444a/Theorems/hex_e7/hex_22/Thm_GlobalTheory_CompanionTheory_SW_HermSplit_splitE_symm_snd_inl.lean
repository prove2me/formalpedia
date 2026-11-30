-- Prove2me | Theorems.hex_e7.hex_22.Thm_GlobalTheory_CompanionTheory_SW_HermSplit_splitE_symm_snd_inl
-- name    : GlobalTheory.CompanionTheory.SW.HermSplit.splitE_symm_snd_inl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:14:37.654752+00:00
-- url     : https://prove2.me/theorems/e72211d5-a5a9-53ad-9885-dc1c52da05a2
-- title:
--   Herm Split: split E symm snd inl
-- statement:
--   The Herm Split construction uses the split E symm snd inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/CoordinateHomeomorphTensorProductMeasure.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/CoordinateHomeomorphTensorProductMeasure.lean#L61-L63

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_cb.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphTensorProductMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSplit

theorem GlobalTheory.CompanionTheory.SW.HermSplit.splitE_symm_snd_inl {R K : Type} {n : ℕ} (q : R × (Fin n → K) × Coords R K n) (j : Fin n) :
    ((splitE R K n).symm q).2 (pairEquiv n (.inl j)) = q.2.1 j := by sorry
