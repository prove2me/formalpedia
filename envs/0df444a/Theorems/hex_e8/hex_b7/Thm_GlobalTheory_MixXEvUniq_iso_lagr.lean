-- Prove2me | Theorems.hex_e8.hex_b7.Thm_GlobalTheory_MixXEvUniq_iso_lagr
-- name    : GlobalTheory.MixXEvUniq.iso_lagr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:11:32.38337+00:00
-- url     : https://prove2.me/theorems/e8b7cc41-8ca1-57d7-8fc2-e9bb8af8cd56
-- title:
--   Mix XEv Uniq: iso lagr
-- statement:
--   The Mix XEv Uniq construction uses the iso lagr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneSeesaw.lean#L184-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneSeesaw.lean#L184-L197

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitive
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
noncomputable section
open GlobalTheory GlobalTheory.MixXEvUniq
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n n₁ d : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {W : Spc F E d}

theorem GlobalTheory.MixXEvUniq.iso_lagr (B : Base F E) (M : Model σ X W) (M₁ : Model σ X₁ W) (H : Plane E n n₁) {j₀ j₁ : ℕ}
    (hH : H.IsAdapted σ B X X₁ j₀ j₁) (z z' : Fin d → AE F E) (m m' : Matrix (Fin n₁) (Fin d) (AE F E))
    (hm : (M₁.co.e m).1 = 0) (hm' : (M₁.co.e m').1 = 0) :
    (M.co.e (Matrix.vecMulVec (incV F H.x) z + incM F H.ι * m)).1 ⬝ᵥ
        (M.co.e (Matrix.vecMulVec (incV F H.x) z' + incM F H.ι * m')).2 =
      (M.co.e (Matrix.vecMulVec (incV F H.x) z' + incM F H.ι * m')).1 ⬝ᵥ
        (M.co.e (Matrix.vecMulVec (incV F H.x) z + incM F H.ι * m)).2 := by sorry
