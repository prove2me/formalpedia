-- Prove2me | Theorems.hex_e9.hex_b6.Thm_PI_EntAtD_W_Br_nest
-- name    : PI.EntAtD.W.Br.nest
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:25.832964+00:00
-- url     : https://prove2.me/theorems/e9b6199c-ba01-5355-a5db-f536333f3dc2
-- title:
--   Br: nest
-- statement:
--   The Br construction uses the nest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L89-L91

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_32.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
open PI.EntAtD.W.Br
variable {H : Type} {N0 N1 : ℕ}
variable [Fintype H]

theorem PI.EntAtD.W.Br.nest {M : Type} [CommMonoid M] (F : H → Fin N0 → Fin N1 → M) :
    ∏ t : H, ∏ a : Fin N0, ∏ b : Fin N1, F t a b = ∏ x : H × Fin N0 × Fin N1, F x.1 x.2.1 x.2.2 := by sorry
