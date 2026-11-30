-- Prove2me | Theorems.hex_dd.hex_28.Thm_PI_OneCosetSharp_W_projA_apply
-- name    : PI.OneCosetSharp.W.projA_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:19:01.480814+00:00
-- url     : https://prove2.me/theorems/dd281843-9840-4958-8312-09de10329b01
-- title:
--   W: proj A apply
-- statement:
--   The W construction uses the proj A apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/projection2/MemFlagUnipotent.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/projection2/MemFlagUnipotent.lean#L56-L57

import Definitions.hex_ee.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_Assemble
import Definitions.hex_ab.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_MemFlagUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OneCosetSharp PI.OneCosetSharp.W
open Loc LocE
variable {k : Type} [Field k] {n c : ℕ}

theorem PI.OneCosetSharp.W.projA_apply (v : Fin (n + c) → k) (l : Fin (n + c)) : (AP : (Fin (n + c) → k) →ₗ[k] _) v l = if l.1 < n then 0 else v l := by sorry
