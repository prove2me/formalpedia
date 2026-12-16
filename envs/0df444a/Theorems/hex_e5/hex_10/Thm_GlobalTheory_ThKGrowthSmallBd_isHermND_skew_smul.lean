-- Prove2me | Theorems.hex_e5.hex_10.Thm_GlobalTheory_ThKGrowthSmallBd_isHermND_skew_smul
-- name    : GlobalTheory.ThKGrowthSmallBd.isHermND_skew_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:05:56.360728+00:00
-- url     : https://prove2.me/theorems/e510700d-52bf-5a84-8b8f-da147d412b52
-- title:
--   Th KGrowth Small Bd: is Herm ND skew smul
-- statement:
--   The Th KGrowth Small Bd construction uses the is Herm ND skew smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftPolynomialGrowthBound.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftPolynomialGrowthBound.lean#L20-L33

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_39.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeil
import Definitions.hex_9e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralFundamentalDomainLeOfMeetsOrbits
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_6c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameCoveringStatement
import Definitions.hex_75.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFiniteStatement
import Definitions.hex_29.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftPolynomialGrowthBound
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct NNReal Matrix ENNReal
open GlobalTheory.WeilM GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThKGrowthSmallBd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThKGrowthSmallBd.isHermND_skew_smul {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {B : Base F E} {d : ℕ} {W : Spc F E d} {r s : ℕ}
    (h : W.IsSkew σ B r s) {c : E} (hc : c ≠ 0) (hcs : σ c = -c) : IsHermND σ (c • W.J.map σ) := by sorry
