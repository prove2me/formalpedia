-- Prove2me | Theorems.hex_e3.hex_8a.Thm_GlobalTheory_SphTheta_TorusFirst_val_one_add_dInv
-- name    : GlobalTheory.SphTheta.TorusFirst.val_one_add_dInv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:02:15.332035+00:00
-- url     : https://prove2.me/theorems/e38ac81d-7e80-58e5-8594-664e522c5f2c
-- title:
--   Torus First: val one add d Inv
-- statement:
--   The Torus First construction uses the val one add d Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelFormValueTorusGeneratorFirstGroup.lean#L174-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelFormValueTorusGeneratorFirstGroup.lean#L174-L188

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.TorusFirst
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.SphTheta.TorusFirst.val_one_add_dInv {ϖ : L} {σ : L →+* L} {q : ℕ} (hU : IsUnramInv ϖ σ q) (h2 : Valued.v (2 : L) = 1) {n : ℕ}
    (k : Fin (n / 2)) (j : Fin n) :
    Valued.v (1 + dInv ϖ n k j) = if j = lo n k then WithZero.exp (1 : ℤ) else 1 := by sorry
