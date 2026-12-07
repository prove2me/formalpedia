-- Prove2me | Theorems.hex_e5.hex_22.Thm_GlobalTheory_XiArchDecay_symp_pair
-- name    : GlobalTheory.XiArchDecay.symp_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:37:14.591542+00:00
-- url     : https://prove2.me/theorems/e522af16-e06c-502f-bd88-a2d1f29a6e10
-- title:
--   Xi Arch Decay: symp pair
-- statement:
--   The Xi Arch Decay construction uses the symp pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelsAdaptedPlaneEigenMap.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelsAdaptedPlaneEigenMap.lean#L42-L51

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedFold
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsAdaptedPlaneEigenMap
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
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.XiArchDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.XiArchDecay.symp_pair (hcm : IsCMExt F E σ) {n d : ℕ} {JX : Matrix (Fin n) (Fin n) E} {JW : Matrix (Fin d) (Fin d) E}
    (hJ : ∀ i j, σ (JW j i) = -JW i j) (x y : Fin d → E) (hxy : form σ JW x y = 1) (a a' : Fin n → E) (l : AE F E) (c : E) :
    symp (cA σ) (-1) (incM F JX) (incM F JW) (l • Matrix.vecMulVec (incV F a) (incV F y))
      (inclR (F := F) (AF F) (σ c) • Matrix.vecMulVec (incV F a') (incV F x)) =
      Algebra.trace (AF F) (AE F E) (l * inclR (F := F) (AF F) c * inclR (F := F) (AF F) (form σ JX a a')) := by sorry
