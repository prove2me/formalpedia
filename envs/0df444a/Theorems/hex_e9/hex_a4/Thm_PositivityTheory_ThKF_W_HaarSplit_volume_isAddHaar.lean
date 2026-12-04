-- Prove2me | Theorems.hex_e9.hex_a4.Thm_PositivityTheory_ThKF_W_HaarSplit_volume_isAddHaar
-- name    : PositivityTheory.ThKF.W.HaarSplit.volume_isAddHaar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:51:54.193483+00:00
-- url     : https://prove2.me/theorems/e9a45ff1-f14e-5edd-859f-dc6e099a231e
-- title:
--   Haar Split: volume is Add Haar
-- statement:
--   The Haar Split construction uses the volume is Add Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ArchimedeanUnitIdempotentSmulMixedSpaceVecPairAs.lean#L293-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ArchimedeanUnitIdempotentSmulMixedSpaceVecPairAs.lean#L293-L297

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_bb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableOfRapidDecay
import Definitions.hex_cc.hex_ec.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanUnitIdempotentSmulMixedSpaceVecPairAs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.W
open PositivityTheory.ThKF.W.HaarSplit
variable (F : Type) [Field F] [NumberField F] (κ : Type)

theorem PositivityTheory.ThKF.W.HaarSplit.volume_isAddHaar [Fintype κ] : (volume : Measure (κ → mixedEmbedding.mixedSpace F)).IsAddHaarMeasure := by sorry
