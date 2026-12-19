-- Prove2me | Theorems.hex_f2.hex_43.Thm_GlobalTheory_LamChi_act_sgD_one
-- name    : GlobalTheory.LamChi.act_sgD_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:50:27.967532+00:00
-- url     : https://prove2.me/theorems/f243c0d0-ff28-5fe3-a633-3851f532636a
-- title:
--   Lam Chi: act sg D one
-- statement:
--   The Lam Chi construction uses the act sg D one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyPolyOfStable.lean#L140-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyPolyOfStable.lean#L140-L152

import Mathlib
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFROfIsLamF
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OpLDOneSubMemTriv
import Definitions.hex_db.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRestrict
import Definitions.hex_f4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommGaloisActionModularTower
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalValueModPrimePowUniqueOddWeight
import Definitions.hex_ed.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondActionStatement
import Definitions.hex_19.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInertiaFixedNearAlmostFixedCoefficientsStatement
import Definitions.hex_6f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyPolyOfStable
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_a6.hex_b7.Thm_GlobalTheory_LamPr_act_sgD_one
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.CyclotomicQExpansion GlobalTheory.KummerEisensteinGalois
open scoped TensorProduct MatrixGroups Matrix
open GlobalTheory.LambdaValuationPowers
open GlobalTheory GlobalTheory.LamChi
open GlobalTheory.LamPr
variable {l : ℕ} [Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.LamChi.act_sgD_one (X : Tower Ω ε) {N w : ℕ} (hN : N ≠ 0) {b : X.Fn l} (hb : b ∈ X.B N l w) :
    X.act l (sgD N l 1 : Matrix (Fin 2) (Fin 2) ℤ) b = b := by sorry
