-- Prove2me | Theorems.hex_e4.hex_1b.Thm_PI_UnitaryGroupMassFormula_AlgWtDualUniq_main
-- name    : PI.UnitaryGroupMassFormula.AlgWtDualUniq.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:26:43.044565+00:00
-- url     : https://prove2.me/theorems/e41ba61a-aa40-466c-b813-43dc416eb27e
-- title:
--   Alg Wt Dual Uniq: main
-- statement:
--   The Alg Wt Dual Uniq construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualUniqueness/Imports.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualUniqueness/Imports.lean#L8-L24

import Definitions.hex_d2.hex_a5.Def_Formalism_LocalToGlobal_AdelicCompactOpens_UniROfUniRT
import Definitions.hex_4c.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualUniqueness_SelfInjective
import Definitions.hex_f6.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualUniqueness_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut Formalism.L2.NG
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AlgWtDualUniq

theorem PI.UnitaryGroupMassFormula.AlgWtDualUniq.main (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) : Formalism.L2.Props.DualUnique L n := by sorry
