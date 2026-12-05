-- Prove2me | Theorems.hex_fe.hex_78.Thm_GlobalTheory_SphTheta_TorusVac_selfDual_map
-- name    : GlobalTheory.SphTheta.TorusVac.selfDual_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:03:08.815958+00:00
-- url     : https://prove2.me/theorems/fe78af2f-106e-55df-9844-e2d3df233033
-- title:
--   Torus Vac: self Dual map
-- statement:
--   The Torus Vac construction uses the self Dual map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedFormTorusTranslateVacuumValue.lean#L62-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedFormTorusTranslateVacuumValue.lean#L62-L77

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_29.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversalStatement
import Definitions.hex_cb.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexIntegralMatricesUnitaryDiagonalTranslate
import Definitions.hex_a9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CayleyUnitaryTorusInvDetIntegralOrderStatement
import Definitions.hex_81.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedFormTorusTranslateVacuumValue
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.TorusVac
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L} {δ : L} {ψ : AddChar L ℂ} {n n' : ℕ}

theorem GlobalTheory.SphTheta.TorusVac.selfDual_map (t : GU σ n') {A : Submodule (intL L) (Matrix (Fin n') (Fin n) L)}
    (hA : SelfDual (pairing σ δ ψ) A) : SelfDual (pairing σ δ ψ) (A.map (lmulI t.1.1)) := by sorry
