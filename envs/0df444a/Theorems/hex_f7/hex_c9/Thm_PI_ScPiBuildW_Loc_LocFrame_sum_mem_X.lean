-- Prove2me | Theorems.hex_f7.hex_c9.Thm_PI_ScPiBuildW_Loc_LocFrame_sum_mem_X
-- name    : PI.ScPiBuildW.Loc.LocFrame.sum_mem_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T13:47:25.525116+00:00
-- url     : https://prove2.me/theorems/f7c9e766-b639-5152-9fbc-82d13c3509ed
-- title:
--   Loc Frame: sum mem X
-- statement:
--   The Loc Frame construction uses the sum mem X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorFrameConstruction/LocalFramePreservesOrthogonal.lean#L218-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorFrameConstruction/LocalFramePreservesOrthogonal.lean#L218-L219

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_PeriodIntegrals_ScPiExists
import Definitions.hex_03.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorFrameConstruction_LocalFramePreservesOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PI PI.ScPiBuildW PI.ScPiBuildW.Loc
open PI.ScPiExists
open PI.ScPiBuildW.Loc.LocFrame
variable {n r k : ℕ} {ε : Fin n → Bool} (L : LocFrame n r k ε)

theorem PI.ScPiBuildW.Loc.LocFrame.sum_mem_X (c : Fin r → ℂ) : ∑ a, c a • L.e a ∈ L.X := by sorry
