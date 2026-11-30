-- Prove2me | Theorems.hex_dc.hex_35.Thm_PI_LocMassTypW_SD_intV_kS
-- name    : PI.LocMassTypW.SD.intV_kS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:22:53.158198+00:00
-- url     : https://prove2.me/theorems/dc354dd2-636b-5bc9-aacf-da62935c3778
-- title:
--   SD: int V k S
-- statement:
--   The SD construction uses the int V k S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L151-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L151-L162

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

theorem PI.LocMassTypW.SD.intV_kS {n : ℕ} (k₁ k₂ : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F))
    {x : Fin n → Fv F v ⊗[F] E} (hx : IntV v x) :
    IntV v (D.kS (k₁.map (v.adicCompletionIntegers F).subtype) (k₂.map (v.adicCompletionIntegers F).subtype) *ᵥ x) := by sorry
