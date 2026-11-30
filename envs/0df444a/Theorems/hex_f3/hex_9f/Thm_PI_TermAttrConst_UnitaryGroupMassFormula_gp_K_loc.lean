-- Prove2me | Theorems.hex_f3.hex_9f.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_K_loc
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.gp_K_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:27:29.460054+00:00
-- url     : https://prove2.me/theorems/f39fc97d-e96d-5496-9170-e571d52feaaf
-- title:
--   Unitary Group Mass Formula: gp K loc
-- statement:
--   The Unitary Group Mass Formula construction uses the gp K loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpLocPSubE.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpLocPSubE.lean#L80-L90

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (p : Ideal (𝓞 E)) [p.IsPrime]

theorem PI.TermAttrConst.UnitaryGroupMassFormula.gp_K_loc {M N : Submodule (𝓞 E) S.V} {c : E} {s : 𝓞 E} (hs : s ∈ p.primeCompl) {k : S.V}
    (hk : s • k ∈ gpK p M N c) : k ∈ gpK p M N c := by sorry
