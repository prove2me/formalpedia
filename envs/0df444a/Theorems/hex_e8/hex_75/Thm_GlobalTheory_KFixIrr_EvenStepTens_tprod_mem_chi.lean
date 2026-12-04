-- Prove2me | Theorems.hex_e8.hex_75.Thm_GlobalTheory_KFixIrr_EvenStepTens_tprod_mem_chi
-- name    : GlobalTheory.KFixIrr.EvenStepTens.tprod_mem_chi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:10:02.355391+00:00
-- url     : https://prove2.me/theorems/e875443b-5669-53e1-ba42-475aa7dcd3d6
-- title:
--   Even Step Tens: tprod mem chi
-- statement:
--   The Even Step Tens construction uses the tprod mem chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L26-L30

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.EvenStepTens
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}

theorem GlobalTheory.KFixIrr.EvenStepTens.tprod_mem_chi (c : ι → ℚ) (g : ι → Formalism.BasicNotions.TH.Pol P Q R S) (hg : ∀ w, g w ∈ chiOne P Q R S (c w)) :
    PiTensorProduct.tprod ℂ g ∈ chiPart ι P Q R S c := by sorry
