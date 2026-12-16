-- Prove2me | Theorems.hex_ef.hex_1d.Thm_GlobalTheory_OffIdemTwo_exists_split
-- name    : GlobalTheory.OffIdemTwo.exists_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:22:36.202119+00:00
-- url     : https://prove2.me/theorems/ef1d3b43-1cf2-5aad-a555-f0d473f2eb44
-- title:
--   Off Idem Two: exists split
-- statement:
--   The Off Idem Two construction uses the exists split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OffIdempotentMemIdealTwoIntegers.lean#L26-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OffIdempotentMemIdealTwoIntegers.lean#L26-L67

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_fb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianReadingFiniteRationalHeisenbergTranslateStatement
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFinitePartLatticeVacuumSign
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_9d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjPEqCP
import Definitions.hex_85.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OffIdempotentMemIdealTwoIntegers
import Theorems.hex_76.hex_59.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_split
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_95.hex_f0.Thm_GlobalTheory_IdemSupport_exists_split
import Theorems.hex_4c.hex_36.Thm_GlobalTheory_LastSteps_exists_split
import Theorems.hex_87.hex_aa.Thm_GlobalTheory_UnRep_NormOne_exists_split
import Theorems.hex_2b.hex_2e.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_SplitIso_exists_split
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.OffIdemTwo
open GlobalTheory.IdemSupport GlobalTheory.OffIdemDen

theorem GlobalTheory.OffIdemTwo.exists_split {K : Type} [Field K] [NumberField K] (c d : 𝓞 K) (hc0 : c ≠ 0) (hd : d ≠ 0) :
    ∃ x y : 𝓞 K, (x : K) / c * c + (y : K) / d * d = 1 ∧
      (∀ Q : HeightOneSpectrum (𝓞 K), ¬ (c ∈ Q.asIdeal ∧ d ∈ Q.asIdeal) →
        ∃ g t : 𝓞 K, g ≠ 0 ∧ g ∉ Q.asIdeal ∧ (x : K) / c = t * (g : K)⁻¹) ∧
      (∀ Q : HeightOneSpectrum (𝓞 K), ¬ (c ∈ Q.asIdeal ∧ d ∈ Q.asIdeal) →
        ∃ g t : 𝓞 K, g ≠ 0 ∧ g ∉ Q.asIdeal ∧ (y : K) / d = t * (g : K)⁻¹) := by sorry
