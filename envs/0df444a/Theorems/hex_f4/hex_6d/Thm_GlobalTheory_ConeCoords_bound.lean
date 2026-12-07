-- Prove2me | Theorems.hex_f4.hex_6d.Thm_GlobalTheory_ConeCoords_bound
-- name    : GlobalTheory.ConeCoords.bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:58:04.076814+00:00
-- url     : https://prove2.me/theorems/f46d64f0-e1d2-5c95-ad73-a9526724692a
-- title:
--   Cone Coords: bound
-- statement:
--   The Cone Coords construction uses the bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairPeriodIdentityCaseATwo.lean#L108-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairPeriodIdentityCaseATwo.lean#L108-L165

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_5b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseATwo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeCoords
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁}
variable {B : Base F E} {r' s' i₀ i₁ : ℕ} {H' : Plane E d d₁}

theorem GlobalTheory.ConeCoords.bound (hS : W.IsSkew σ B r' s') (hA : H'.IsAdapted σ B W W₁ i₀ i₁) (M : Model σ X W) {x : Fin n → E}
    (hx : ∃ i, x i ≠ 0) :
    ∃ (m : ℕ) (y : Fin m → Fin n → AE F E) (K : ℝ), ∀ a : AE F E,
      1 + ‖coordI M (a • Matrix.vecMulVec (incV F x) (incV F H'.y))‖ + ∑ w, ‖piInf (B.emb w) a‖ ≤
        K * (1 + ∑ j, |omega (trP F (Fin n × Fin d)) (coordI M (a • Matrix.vecMulVec (incV F x) (incV F H'.y)))
          (coordI M (Matrix.vecMulVec (y j) (incV F H'.x)))|) := by sorry
