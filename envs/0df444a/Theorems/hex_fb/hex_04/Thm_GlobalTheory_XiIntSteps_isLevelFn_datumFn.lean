-- Prove2me | Theorems.hex_fb.hex_04.Thm_GlobalTheory_XiIntSteps_isLevelFn_datumFn
-- name    : GlobalTheory.XiIntSteps.isLevelFn_datumFn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:47:45.109516+00:00
-- url     : https://prove2.me/theorems/fb042c1a-4d48-5530-ae92-89a5a426e69f
-- title:
--   Xi Int Steps: is Level Fn datum Fn
-- statement:
--   The Xi Int Steps construction uses the is Level Fn datum Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContainsRayFieldOfRayIn.lean#L79-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContainsRayFieldOfRayIn.lean#L79-L143

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_d4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliarySquarefreeLevelTwistPlaces
import Definitions.hex_3a.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesRay
import Definitions.hex_91.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSelfDualLatticeIffIntegralFrameMatricesHalf
import Definitions.hex_91.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCoverFormsMulComponentFunctionStatement
import Definitions.hex_00.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaWeilTwist
import Definitions.hex_f5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistHeckeCharacter
import Definitions.hex_99.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameHeckeCharTrivialOnFiniteUnitsCongOne
import Definitions.hex_ba.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChangeOfSplittingPair
import Definitions.hex_c8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryAdelicCharOfHeckeChar
import Definitions.hex_17.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterQuotientValuesInEmbeddingField
import Definitions.hex_df.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRayFieldEmbedding
import Definitions.hex_f7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComplexLinearExtensionCoefficientMap
import Definitions.hex_7b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvPlaceNormProductMemCoefficientRing
import Definitions.hex_80.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceInUnique
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceOfValuationRing
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContainsRayFieldOfRayIn
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.FWT
  Formalism.IndefR.Links IsDedekindDomain NumberField GlobalTheory.ExportSeries Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels GlobalTheory.SeriesTie
  GlobalTheory.SeriesTie.UnivRat
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.XiIntSteps
variable {D : D7}
variable {S T : HSp D}
open Classical

theorem GlobalTheory.XiIntSteps.isLevelFn_datumFn {B : Base S T} (hB : B.Good) {Q : Finset (Pl D.host.E)} (hQ : B.admitted Q)
    (hbad : ∀ PP, PP ∈ B.G.Pg ∨ PP ∈ B.de.Q ∪ Q →
      ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal)
    (N : ℕ) (hN : ∀ PP, PP ∈ B.G.Pg ∨ PP ∈ B.de.Q ∪ Q → (N : 𝓞 D.host.E) ∈ PP.asIdeal) (k : Subring ℂ)
    (h1 : ∀ u, ((B.G.P.chi u : ℂˣ) : ℂ) ∈ k) (h2 : ∀ PP ∈ B.G.Pg, ∀ x, ((B.G.muC PP x : ℂˣ) : ℂ) ∈ k)
    (h3 : ∀ PP ∈ B.de.Q, ∀ x, ((B.de.resC PP x : ℂˣ) : ℂ) ∈ k)
    (φ : ∀ PP : ↥Q, Matrix (Fin T.rank) (Fin S.rank) (kP PP.1) → ℂ) (h4 : ∀ PP y, φ PP y ∈ k) :
    GlobalTheory.IndefiniteRowSideFullHecke.TwistSeries.IsLevelFn (halfIdem B.G.Pg (B.de.Q ∪ Q)) (latO S T B.F.ΛS B.F.ΛT fun _ => True) N
      (B.F.datumFn B.G (B.de.Q ∪ Q) (B.locFn Q φ)) ∧ ∀ t, B.F.datumFn B.G (B.de.Q ∪ Q) (B.locFn Q φ) t ∈ k := by sorry
