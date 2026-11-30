-- Prove2me | Theorems.hex_f0.hex_6f.Thm_PI_LocMassTypW_WGramP_hR_ratV
-- name    : PI.LocMassTypW.WGramP.hR_ratV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:23:46.674056+00:00
-- url     : https://prove2.me/theorems/f06f55fb-d939-5dcb-b92a-897750fb3e13
-- title:
--   WGram P: h R rat V
-- statement:
--   The WGram P construction uses the h R rat V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L76-L81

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

theorem PI.LocMassTypW.WGramP.hR_ratV (v : HeightOneSpectrum (𝓞 F)) (a b : Fin n → E) :
    hR (Fv F v) σ J (ratV (F := F) (Fv F v) a) (ratV (F := F) (Fv F v) b) =
      inclR (Fv F v) (hE σ J a b) := by sorry
