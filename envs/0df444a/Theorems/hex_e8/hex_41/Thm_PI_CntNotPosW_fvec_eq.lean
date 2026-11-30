-- Prove2me | Theorems.hex_e8.hex_41.Thm_PI_CntNotPosW_fvec_eq
-- name    : PI.CntNotPosW.fvec_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:04:24.187981+00:00
-- url     : https://prove2.me/theorems/e841e5fd-b909-4738-9543-9f0b06562c86
-- title:
--   Cnt Not Pos W: fvec eq
-- statement:
--   The Cnt Not Pos W construction uses the fvec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/LeadingMinorFullEqProd.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/LeadingMinorFullEqProd.lean#L41-L52

import Mathlib
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
import Definitions.hex_fb.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_LeadingMinorFullEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotPosW
open Matrix Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : ℕ}

theorem PI.CntNotPosW.fvec_eq (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) (b : Fin (r + 1)) :
    F'.fvec b = ∑ c, Um F F' c b • gv F F' c := by sorry
