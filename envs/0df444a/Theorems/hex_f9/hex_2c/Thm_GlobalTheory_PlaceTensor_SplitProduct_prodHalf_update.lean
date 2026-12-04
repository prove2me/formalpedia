-- Prove2me | Theorems.hex_f9.hex_2c.Thm_GlobalTheory_PlaceTensor_SplitProduct_prodHalf_update
-- name    : GlobalTheory.PlaceTensor.SplitProduct.prodHalf_update
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:53:46.929494+00:00
-- url     : https://prove2.me/theorems/f92c1ca5-a9fa-5700-9614-2ada89117465
-- title:
--   Split Product: prod Half update
-- statement:
--   The Split Product construction uses the prod Half update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SingleMulSingle.lean#L89-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SingleMulSingle.lean#L89-L107

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_38.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PlaceTensor GlobalTheory.PlaceTensor.SplitProduct
variable {D : D7}

theorem GlobalTheory.PlaceTensor.SplitProduct.prodHalf_update {S T : HSp D} {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → AE D)
    (Φ : ι → WO S T → ℂ) {j : ι} (hj : j ∈ s) (c : ℂ) (g h : WO S T → ℂ) :
    prodHalf s a (Function.update Φ j (c • g + h)) =
      c • prodHalf s a (Function.update Φ j g) + prodHalf s a (Function.update Φ j h) := by sorry
