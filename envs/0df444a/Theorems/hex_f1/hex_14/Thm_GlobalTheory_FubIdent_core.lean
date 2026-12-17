-- Prove2me | Theorems.hex_f1.hex_14.Thm_GlobalTheory_FubIdent_core
-- name    : GlobalTheory.FubIdent.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:44:23.656574+00:00
-- url     : https://prove2.me/theorems/f1149770-53b1-5398-a89b-329d20fb12bf
-- title:
--   Fub Ident: core
-- statement:
--   The Fub Ident construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegralDensityFormula.lean#L26-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegralDensityFormula.lean#L26-L118

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_a7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDensityPushforwardIntegral
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_18.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOffClosedSubsetStatement
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFibreOverCellStatement
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralDensityChartStatement
import Definitions.hex_b0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPositiveNegativePartsStatement
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegralDensityFormula
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_FamSiegel_core
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SS_Dil_core
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_SS_LinCore_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_5a.hex_24.Thm_GlobalTheory_TripleGlue_DensePart_restrict
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_ZH_MulExtend_core
import Theorems.hex_c7.hex_1d.Thm_GlobalTheory_ZM_SymmCommutant_core
import Theorems.hex_9f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_core
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
open GlobalTheory GlobalTheory.FubIdent

theorem GlobalTheory.FubIdent.core {β α : Type} [MeasurableSpace β] [MeasurableSpace α] (μ : Measure β) (ν : Measure α)
    (K : Set β) (hK : MeasurableSet K) (a G : β → ℝ) (φ : β → α → ℝ)
    (hφ : ∀ u ∈ K, AEMeasurable (φ u) ν) (hint : ∀ u ∈ K, ∫ x, φ u x ∂ν = G u)
    (ha : AEMeasurable a (μ.restrict K)) (hG : AEMeasurable G (μ.restrict K))
    (hpp : AEMeasurable (fun u => ∫⁻ x, ENNReal.ofReal (a u) * ENNReal.ofReal (φ u x) ∂ν) (μ.restrict K))
    (hmp : AEMeasurable (fun u => ∫⁻ x, ENNReal.ofReal (-a u) * ENNReal.ofReal (φ u x) ∂ν) (μ.restrict K))
    (hapos : AEMeasurable (fun u => ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (φ u x) ∂ν) (μ.restrict K))
    (haneg : AEMeasurable (fun u => ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (-φ u x) ∂ν) (μ.restrict K))
    (hfp : (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (φ u x) ∂ν ∂μ) ≠ ⊤)
    (hfn : (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (-φ u x) ∂ν ∂μ) ≠ ⊤) :
    ((∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (a u) * ENNReal.ofReal (φ u x) ∂ν ∂μ) +
        (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (-a u) * ENNReal.ofReal (-φ u x) ∂ν ∂μ) +
        ((∫⁻ u in K, ENNReal.ofReal (a u) * ENNReal.ofReal (-G u) ∂μ) +
          ∫⁻ u in K, ENNReal.ofReal (-a u) * ENNReal.ofReal (G u) ∂μ) =
      (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (a u) * ENNReal.ofReal (-φ u x) ∂ν ∂μ) +
        (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (-a u) * ENNReal.ofReal (φ u x) ∂ν ∂μ) +
        ((∫⁻ u in K, ENNReal.ofReal (a u) * ENNReal.ofReal (G u) ∂μ) +
          ∫⁻ u in K, ENNReal.ofReal (-a u) * ENNReal.ofReal (-G u) ∂μ)) ∧
    (∫⁻ u in K, ENNReal.ofReal |a u| * ENNReal.ofReal (G u) ∂μ) +
        (∫⁻ u in K, ENNReal.ofReal |a u| * ENNReal.ofReal (-G u) ∂μ) ≤
      (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (φ u x) ∂ν ∂μ) +
        ∫⁻ u in K, ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (-φ u x) ∂ν ∂μ := by sorry
