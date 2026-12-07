-- Prove2me | Theorems.hex_df.hex_7a.Thm_GlobalTheory_RealLift_DConst_atPl_tprod
-- name    : GlobalTheory.RealLift.DConst.atPl_tprod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:54:54.589509+00:00
-- url     : https://prove2.me/theorems/df7a981b-8d69-5cc3-b328-9a83d63b8fae
-- title:
--   DConst: at Pl tprod
-- statement:
--   The DConst construction uses the at Pl tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceSplittingConstantHalfRealPlaces.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceSplittingConstantHalfRealPlaces.lean#L47-L56

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_6c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralCircleOneParameterUnitaryRealPlaceStatement
import Definitions.hex_64.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExtensionAdelesEqOneOfMulConjEqOneStatement
import Definitions.hex_7f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2DiagonalOne
import Definitions.hex_e5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedAtInfinityAdeleEqZeroOfComplexComponent
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanPairNegativeSymplecticPairing
import Definitions.hex_67.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceSplittingConstantHalfRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.DConst

theorem GlobalTheory.RealLift.DConst.atPl_tprod {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V] (w : ι)
    (L : Module.End ℂ V) (f : ι → V) :
    atPl (V := fun _ => V) w L (PiTensorProduct.tprod ℂ f) = PiTensorProduct.tprod ℂ (Function.update f w (L (f w))) := by sorry
