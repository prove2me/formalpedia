-- Prove2me | Theorems.hex_ff.hex_31.Thm_GlobalTheory_ValAct_integral_mul_multT_eq
-- name    : GlobalTheory.ValAct.integral_mul_multT_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:37:37.04534+00:00
-- url     : https://prove2.me/theorems/ff316941-d691-5e8f-a375-37a6826c10d7
-- title:
--   Val Act: integral mul mult T eq
-- statement:
--   The Val Act construction uses the integral mul mult T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableScalarActionMultiplicityMapValues.lean#L25-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableScalarActionMultiplicityMapValues.lean#L25-L75

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_9a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurMultMultiplicitySpacesOfRapidDecayStatement
import Definitions.hex_86.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FubiniRightConvolutionBoundedContinuousStatement
import Definitions.hex_ab.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RightConvEqSmulOfInnerTranslatesStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultTApplyRapidDec
import Definitions.hex_04.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TopStepVectorProperty
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_3f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealMeasureUniformInTupleOfThetaLiftScalar
import Definitions.hex_ee.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTEquiv
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_51.hex_d3.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfVec
import Definitions.hex_42.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableScalarActionMultiplicityMapValues
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ValAct

theorem GlobalTheory.ValAct.integral_mul_multT_eq : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ), ∀ t ∈ MultT θ M J χ, ∀ (w : M.Vec) (m : Measure (GinfC V)), m.IsHaarMeasure → ∀ (α : GinfC V → ℂ) (c : ℂ), Integrable α m → (∀ b : ∀ τ, M.H τ, ∫ h, α h * coefR θ M b (fun τ => w τ) h ∂m = c * ∏ τ, ⟪b τ, (w τ : M.H τ)⟫_ℂ) → ∀ x, ∫ h, α h * t (PiTensorProduct.tprod ℂ w) (x * h) ∂m = c * t (PiTensorProduct.tprod ℂ w) x := by sorry
