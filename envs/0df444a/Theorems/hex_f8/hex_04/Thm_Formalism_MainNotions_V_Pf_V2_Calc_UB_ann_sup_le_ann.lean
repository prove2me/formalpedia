-- Prove2me | Theorems.hex_f8.hex_04.Thm_Formalism_MainNotions_V_Pf_V2_Calc_UB_ann_sup_le_ann
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.UB.ann_sup_le_ann
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:36:18.547046+00:00
-- url     : https://prove2.me/theorems/f804a8bc-a8ed-5f24-84d6-7b2f6b343a1b
-- title:
--   UB: ann sup le ann
-- statement:
--   The UB construction uses the ann sup le ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleUB.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleUB.lean#L9-L21

import Definitions.hex_e8.hex_de.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RulePos
import Definitions.hex_56.hex_89.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleUB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter

theorem Formalism.MainNotions.V.Pf.V2.Calc.UB.ann_sup_le_ann {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    (F : GMod B R k) (s : R) (d : Deg k) : F.Ann ⊔ Ideal.span {s} ≤ (F.ann s d).Ann := by sorry
