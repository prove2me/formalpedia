-- Prove2me | Theorems.hex_e0.hex_ba.Thm_PI_LocMassTypW_SD_stdH_kS
-- name    : PI.LocMassTypW.SD.stdH_kS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:22:43.072415+00:00
-- url     : https://prove2.me/theorems/e0ba8729-e066-5b7f-a7db-9ca5517da371
-- title:
--   SD: std H k S
-- statement:
--   The SD construction uses the std H k S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L134-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L134-L149

import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v)

theorem PI.LocMassTypW.SD.stdH_kS {n : ℕ} (k₁ k₂ : Matrix (Fin n) (Fin n) (Fv F v)) (h21 : k₂ᵀ * k₁ = 1)
    (h12 : k₁ᵀ * k₂ = 1) (x y : Fin n → Fv F v ⊗[F] E) :
    stdH σ (D.kS k₁ k₂ *ᵥ x) (D.kS k₁ k₂ *ᵥ y) = stdH σ x y := by sorry
