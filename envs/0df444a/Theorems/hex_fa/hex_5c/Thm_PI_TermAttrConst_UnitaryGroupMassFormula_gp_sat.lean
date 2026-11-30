-- Prove2me | Theorems.hex_fa.hex_5c.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_sat
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.gp_sat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:27:36.371083+00:00
-- url     : https://prove2.me/theorems/fa5c822b-2c4f-5e87-a916-fc571f21836f
-- title:
--   Unitary Group Mass Formula: gp sat
-- statement:
--   The Unitary Group Mass Formula construction uses the gp sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpMfixLeU.lean#L66-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpMfixLeU.lean#L66-L108

import Mathlib
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
import Definitions.hex_ba.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixLeU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.gp_sat (p : Ideal (𝓞 E)) [p.IsPrime] (F : LFlag S r T) (hl : IsLift Λ F)
    (hprim : ∀ c : E, c • F.fl.z ∈ Lsub Λ F → ∃ o : 𝓞 E, (o : E) = c) :
    ∀ w ∈ Formalism.HermitianLatticesTheory.localization₂ p Λ, w ∈ gpU F → w ∈ Formalism.HermitianLatticesTheory.localization₂ p (gpMfix Λ F) := by sorry
