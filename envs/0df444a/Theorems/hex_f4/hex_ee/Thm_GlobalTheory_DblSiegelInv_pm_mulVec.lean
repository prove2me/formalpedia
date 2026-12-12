-- Prove2me | Theorems.hex_f4.hex_ee.Thm_GlobalTheory_DblSiegelInv_pm_mulVec
-- name    : GlobalTheory.DblSiegelInv.pm_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:03:49.784482+00:00
-- url     : https://prove2.me/theorems/f4eef189-fecc-5ca8-808f-4ff19012fdad
-- title:
--   Dbl Siegel Inv: pm mul Vec
-- statement:
--   The Dbl Siegel Inv construction uses the pm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairEquivariance.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairEquivariance.lean#L57-L60

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Definitions.hex_33.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairEquivariance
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
open GlobalTheory GlobalTheory.DblSiegelInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.DblSiegelInv.pm_mulVec {n n₁ : ℕ} (H : Plane E n n₁) (c : Unit ⊕ (Fin n₁ ⊕ Unit) → E) :
    pm H *ᵥ c = c (Sum.inl ()) • H.x + H.ι *ᵥ (fun j => c (Sum.inr (Sum.inl j))) + c (Sum.inr (Sum.inr ())) • H.y := by sorry
