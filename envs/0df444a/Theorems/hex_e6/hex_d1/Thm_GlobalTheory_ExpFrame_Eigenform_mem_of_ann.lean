-- Prove2me | Theorems.hex_e6.hex_d1.Thm_GlobalTheory_ExpFrame_Eigenform_mem_of_ann
-- name    : GlobalTheory.ExpFrame.Eigenform.mem_of_ann
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:10:27.957059+00:00
-- url     : https://prove2.me/theorems/e6d191cc-c6b8-55bc-a7fa-34d1ceb88fd6
-- title:
--   Eigenform: mem of ann
-- statement:
--   The Eigenform construction uses the mem of ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharZeroEigenformSurvivingCompositionFacto.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharZeroEigenformSurvivingCompositionFacto.lean#L20-L32

import Mathlib
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndMapRangeField
import Definitions.hex_05.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JKInvOfTriv
import Definitions.hex_2a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapExists
import Definitions.hex_46.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralHeckeEigensystemDeligneSerreStatement
import Definitions.hex_34.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleFiniteFrameLatticeFormsStatement
import Definitions.hex_46.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentFrameFormsBaseChangeStatement
import Definitions.hex_a8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftFormsToLatticeOfFiniteInvertibleStabilisersStatement
import Definitions.hex_9b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNatCastFrameCoeffRingNotDvdStatement
import Definitions.hex_b9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylEqBotOfNotAntitoneStatement
import Definitions.hex_ab.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharZeroEigenformSurvivingCompositionFacto
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Eigenform

theorem GlobalTheory.ExpFrame.Eigenform.mem_of_ann {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (m : Ideal R) [m.IsPrime]
    (hne : ¬ Subsingleton (LocalizedModule m.primeCompl M)) (p : R) (hp : ∀ x : M, p • x = 0) : p ∈ m := by sorry
