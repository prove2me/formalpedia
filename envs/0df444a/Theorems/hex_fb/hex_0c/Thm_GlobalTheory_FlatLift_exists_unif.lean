-- Prove2me | Theorems.hex_fb.hex_0c.Thm_GlobalTheory_FlatLift_exists_unif
-- name    : GlobalTheory.FlatLift.exists_unif
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:55:26.346345+00:00
-- url     : https://prove2.me/theorems/fb0cf654-64e0-53a1-9fdf-23f5a79e6c78
-- title:
--   Flat Lift: exists unif
-- statement:
--   The Flat Lift construction uses the exists unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatVectorEqUnitMulCentralTranslateLiftVector.lean#L31-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatVectorEqUnitMulCentralTranslateLiftVector.lean#L31-L50

import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsCentAtScalar
import Definitions.hex_d4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRepCentralActsByDilationUnitStatement
import Definitions.hex_f1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftVectorEqUnitMulDilatedFlatDatumStatement
import Definitions.hex_73.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVectorEqUnitMulCentralTranslateLiftVector
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1f.hex_37.Thm_Formalism_L2_NC_exists_unif
import Theorems.hex_92.hex_02.Thm_Formalism_L2_Pj_LocFldPf_exists_unif
import Theorems.hex_6f.hex_1c.Thm_Formalism_MainNotions_product_first_zeroth_parts_exists_unif
import Theorems.hex_e3.hex_0f.Thm_GlobalTheory_AdicCompl_exists_unif
import Theorems.hex_7c.hex_40.Thm_GlobalTheory_CMCurveCompare_exists_unif
import Theorems.hex_33.hex_92.Thm_GlobalTheory_Ex_OneGen_exists_unif
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_HeckeParts_exists_unif
import Theorems.hex_82.hex_ed.Thm_GlobalTheory_OrthoMetric_exists_unif
import Theorems.hex_9d.hex_8b.Thm_GlobalTheory_PrimeUnif_exists_unif
import Theorems.hex_d3.hex_e9.Thm_P2M_Formalism_BasicNotions_Examples__Tame_exists_unif_24bb7d189213
import Theorems.hex_d1.hex_24.Thm_PI_SplitIntLoc_Proof_exists_unif
import Theorems.hex_1b.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_T0_HeightMultiplicativity_exists_unif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.FlatLift

theorem GlobalTheory.FlatLift.exists_unif (E : Type) [Field E] [NumberField E] (Q : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E))) :
    ∃ ϖ : 𝓞 E, ϖ ≠ 0 ∧ ∀ PP ∈ Q, ϖ ∈ PP.asIdeal ∧ ϖ ∉ PP.asIdeal ^ 2 := by sorry
