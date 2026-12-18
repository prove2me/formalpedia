-- Prove2me | Theorems.hex_e1.hex_71.Thm_GlobalTheory_HermitianSkewAdaptation_cast_rank
-- name    : GlobalTheory.HermitianSkewAdaptation.cast_rank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T04:23:03.643997+00:00
-- url     : https://prove2.me/theorems/e171a0b3-1bc6-5ecf-a85a-5644da29571b
-- title:
--   Hermitian Skew Adaptation: cast rank
-- statement:
--   The Hermitian Skew Adaptation construction uses the cast rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TowerStageSuccessorCoefficients.lean#L321-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TowerStageSuccessorCoefficients.lean#L321-L329

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_3d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneSplit
import Definitions.hex_e5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepFirst
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageSuccessorCoefficients
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HermitianSkewAdaptation
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.PlaneSkew
open GlobalTheory.AdelicU (IsSplitBasis)
open scoped Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.HermitianSkewAdaptation.cast_rank (B : Base F E) {a b n : ℕ} (hn : n = b + 2) (Γ : Geo σ a n) (Γ₁ : Geo σ a b) (H : Plane E n b)
    (H' : Plane E (a + n) (a + b)) (R : RealMaps F a n) (h1 : Γ₁.V = Γ.V) (h2 : Γ₁.p = Γ.p) (h3 : Γ₁.q + 1 = Γ.q)
    (h4 : H.IsAdapted σ B Γ.V' Γ₁.V' 0 (b + 1)) (h5 : H'.IsAdapted σ B Γ.W Γ₁.W a (a + b + 1)) :
    ∃ (Γ' : Geo σ a (b + 2)) (K : Plane E (b + 2) b) (K' : Plane E (a + (b + 2)) (a + b)) (R' : RealMaps F a (b + 2)),
      Γ₁.V = Γ'.V ∧ Γ₁.p = Γ'.p ∧ Γ₁.q + 1 = Γ'.q ∧ K.IsAdapted σ B Γ'.V' Γ₁.V' 0 (b + 1) ∧
      K'.IsAdapted σ B Γ'.W Γ₁.W a (a + b + 1) ∧
      ∀ X κ, GlobalTheory.SqStepK.HasConstR B Γ R X κ → GlobalTheory.SqStepK.HasConstR B Γ' R' X κ := by sorry
