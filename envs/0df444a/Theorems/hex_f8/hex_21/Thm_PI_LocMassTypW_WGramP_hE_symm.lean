-- Prove2me | Theorems.hex_f8.hex_21.Thm_PI_LocMassTypW_WGramP_hE_symm
-- name    : PI.LocMassTypW.WGramP.hE_symm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:43:53.610408+00:00
-- url     : https://prove2.me/theorems/f8212b3a-7d90-52b1-985d-ce6fa6bb1031
-- title:
--   WGram P: h E symm
-- statement:
--   The WGram P construction uses the h E symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L43-L51

import Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW PI.LocMassTypW.WGramP
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem PI.LocMassTypW.WGramP.hE_symm (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (x y : Fin n → E) :
    hE σ J x y = σ (hE σ J y x) := by sorry
