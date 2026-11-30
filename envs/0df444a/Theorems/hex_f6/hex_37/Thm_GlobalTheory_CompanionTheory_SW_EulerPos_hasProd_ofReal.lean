-- Prove2me | Theorems.hex_f6.hex_37.Thm_GlobalTheory_CompanionTheory_SW_EulerPos_hasProd_ofReal
-- name    : GlobalTheory.CompanionTheory.SW.EulerPos.hasProd_ofReal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:11:46.688473+00:00
-- url     : https://prove2.me/theorems/f637562c-9a97-5adb-90da-7bf1e6bf6b1c
-- title:
--   Euler Pos: has Prod of Real
-- statement:
--   The Euler Pos construction uses the has Prod of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FinprodEqIndicator.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FinprodEqIndicator.lean#L22-L27

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6d.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliable
import Definitions.hex_1e.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjections
import Definitions.hex_bf.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitProductClosureProperties
import Definitions.hex_1c.hex_19.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PureAdelicFunctionMeasurable
import Definitions.hex_17.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FinprodEqIndicator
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.EulerPos

theorem GlobalTheory.CompanionTheory.SW.EulerPos.hasProd_ofReal {ι : Type*} {a : ι → ℝ} {p : ℝ} (hp : HasProd a p) (h0 : ∀ i, 0 ≤ a i) :
    HasProd (fun i => ENNReal.ofReal (a i)) (ENNReal.ofReal p) := by sorry
