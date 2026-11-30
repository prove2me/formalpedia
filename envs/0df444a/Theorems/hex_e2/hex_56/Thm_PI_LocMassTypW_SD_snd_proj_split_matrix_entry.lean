-- Prove2me | Theorems.hex_e2.hex_56.Thm_PI_LocMassTypW_SD_snd_proj_split_matrix_entry
-- name    : PI.LocMassTypW.SD.snd_proj_split_matrix_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:22:55.575135+00:00
-- url     : https://prove2.me/theorems/e256753b-76ab-5b63-899a-c8ad9819b31d
-- title:
--   SD: snd proj split matrix entry
-- statement:
--   The SD construction uses the snd proj split matrix entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L95-L96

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

theorem PI.LocMassTypW.SD.snd_proj_split_matrix_entry {n : ℕ} (k₁ k₂ : Matrix (Fin n) (Fin n) (Fv F v)) (i j : Fin n) :
    D.π₂ (D.kS k₁ k₂ i j) = k₂ i j := by sorry
