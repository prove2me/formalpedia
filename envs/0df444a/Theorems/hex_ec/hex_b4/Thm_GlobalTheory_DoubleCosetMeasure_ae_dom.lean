-- Prove2me | Theorems.hex_ec.hex_b4.Thm_GlobalTheory_DoubleCosetMeasure_ae_dom
-- name    : GlobalTheory.DoubleCosetMeasure.ae_dom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:26:17.028109+00:00
-- url     : https://prove2.me/theorems/ecb42efc-f789-50df-b32b-3cd78a108880
-- title:
--   Double Coset Measure: ae dom
-- statement:
--   The Double Coset Measure construction uses the ae dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselDoubleCosetMeasureBigCellEq.lean#L119-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselDoubleCosetMeasureBigCellEq.lean#L119-L138

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_6e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBigCellHaarDensityConstantStatement
import Definitions.hex_7d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankOneUnitaryIntegrationFormulaExactConstantStatement
import Definitions.hex_64.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselDoubleCosetMeasureBigCellEq
import Theorems.hex_bc.hex_b9.Thm_Formalism_FourierDecayAlt_P_B2x1_invM_meas
import Theorems.hex_8f.hex_11.Thm_Formalism_FourierDecayAlt_P_B2x2_invM_meas
import Theorems.hex_ca.hex_41.Thm_Formalism_FourierDecayAlt_P_B2x9_invM_meas
import Theorems.hex_f8.hex_51.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_invM_meas
import Theorems.hex_b1.hex_9e.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_mulM_meas
import Theorems.hex_f8.hex_59.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_invM_meas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal NNReal
open GlobalTheory GlobalTheory.DoubleCosetMeasure
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RankOneEmbeddings
variable {k r : ℕ}
attribute [local fun_prop] In.mulM_meas R1.invM_meas In.sgF_meas

theorem GlobalTheory.DoubleCosetMeasure.ae_dom (z z' : Fin (2 * r + k + 1) → ℂ) :
    ∀ᵐ q ∂(volume.withDensity fun q : (Fin r → ℂ) × ℂ => ENNReal.ofReal (bcWeight k r (Tz k r z) (Tz k r z') q)),
      (∀ a, q.1 a ≠ 0) ∧ q.2 ∈ R1.Om k r z z' := by sorry
