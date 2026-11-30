-- Prove2me | Theorems.hex_ee.hex_38.Thm_CCRuleCW_act_leib
-- name    : CCRuleCW.act_leib
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T15:54:49.601646+00:00
-- url     : https://prove2.me/theorems/ee383590-f42d-4eeb-8458-fbbb4ac0202e
-- title:
--   CCRule CW: act leib
-- statement:
--   The CCRule CW construction uses the act leib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ChainRuleSmooth/Curves.lean#L172-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ChainRuleSmooth/Curves.lean#L172-L185

import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_Curves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate Nat ContDiff
noncomputable section
open CCRuleCW
open Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem CCRuleCW.act_leib (o : Bool × B.Mat k r) (hX : B.inLie k r o.2) (Q : B.Mat k r → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (H : B.Mat k r → E) (hH : B.CkOn (⊤ : ℕ∞) (B.GV k r) H) (g : B.Mat k r) (hg : g ∈ B.GV k r) :
    act o (fun x => Q x • H x) g = act o Q g • H g + Q g • act o H g := by sorry
