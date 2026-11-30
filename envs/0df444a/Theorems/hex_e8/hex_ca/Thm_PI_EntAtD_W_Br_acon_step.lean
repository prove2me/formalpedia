-- Prove2me | Theorems.hex_e8.hex_ca.Thm_PI_EntAtD_W_Br_acon_step
-- name    : PI.EntAtD.W.Br.acon_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:17.303444+00:00
-- url     : https://prove2.me/theorems/e8ca376d-676b-5d36-a5be-5f7ac3a4dfef
-- title:
--   Br: acon step
-- statement:
--   The Br construction uses the acon step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L286-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L286-L308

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

theorem PI.EntAtD.W.Br.acon_step (P : PolyXZ H N0 N1) (m : XV H N0 →₀ ℕ) (κ : ZV H N0 N1 →₀ ℕ) (n n' : H → ℕ) (t : H)
    (hn : ∀ s, n s = n' s + if s = t then 1 else 0) :
    ((n' t : ℤ) + 1) * Acon P m κ n =
      ∑ a : Fin N0, ∑ b : Fin N1,
        ((κ (zT t a b) : ℤ) + 1) * ((κ (zF t a b) : ℤ) + 1) * Acon P m (up κ t a b) n' := by sorry
