-- Prove2me | Theorems.hex_fc.hex_6a.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_genFun_gen
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.genFun_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:50:21.659274+00:00
-- url     : https://prove2.me/theorems/fc6ae847-a538-5f69-b4a8-f968ff988fc1
-- title:
--   Unitary Group Mass Formula: gen Fun gen
-- statement:
--   The Unitary Group Mass Formula construction uses the gen Fun gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GenericityConstantDoubleCosets.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GenericityConstantDoubleCosets.lean#L37-L46

import Mathlib
import Definitions.hex_25.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GeneratorMemLocalLatticeBackward
import Definitions.hex_95.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_RelevanceConstantDoubleCosets
import Definitions.hex_bc.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GenericityConstantDoubleCosets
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
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.genFun_gen (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (Pc : LFlag S r T' → Prop) (g : ℕ)
    (hFl : IsLift Λ F) (hFc : IsFixedConv Λ g F)
    (hPc : ∀ x, Pc x → IsLift Λ x ∧ IsAdmissible Λ g F x ∧ IsFixedConv Λ g x) :
    GenFun Λ F Pc g := by sorry
