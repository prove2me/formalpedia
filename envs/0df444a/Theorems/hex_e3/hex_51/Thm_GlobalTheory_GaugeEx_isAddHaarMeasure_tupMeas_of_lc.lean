-- Prove2me | Theorems.hex_e3.hex_51.Thm_GlobalTheory_GaugeEx_isAddHaarMeasure_tupMeas_of_lc
-- name    : GlobalTheory.GaugeEx.isAddHaarMeasure_tupMeas_of_lc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:34:17.794132+00:00
-- url     : https://prove2.me/theorems/e351f2a1-1109-4442-998e-cbf177f364fd
-- title:
--   Gauge Ex: is Add Haar Measure tup Meas of lc
-- statement:
--   The Gauge Ex construction uses the is Add Haar Measure tup Meas of lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniqueStdHermitianFibreProductOfRankGeThre.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniqueStdHermitianFibreProductOfRankGeThre.lean#L17-L23

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_56.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyLocalDensityStandardLatticeBoundStatement
import Definitions.hex_4b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdelesStatement
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_a3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureBasicPropertiesStatement
import Definitions.hex_4c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRestrictedProductTupleMeasureStatement
import Definitions.hex_3a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_47.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueStdHermitianFibreProductOfRankGeThre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx

theorem GlobalTheory.GaugeEx.isAddHaarMeasure_tupMeas_of_lc {S : Type} [AddCommGroup S] [TopologicalSpace S]
    [IsTopologicalAddGroup S] [LocallyCompactSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] (lam : Measure S) (h : lam.IsAddHaarMeasure) (n M : ℕ) :
    (tupMeas lam n M).IsAddHaarMeasure := by sorry
