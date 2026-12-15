-- Prove2me | Theorems.hex_de.hex_5d.Thm_AdaptiveRefresh_Main_Reduction_resumeDispatchCode_correct
-- name    : AdaptiveRefresh.Main.Reduction.resumeDispatchCode_correct
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T20:36:43.280494+00:00
-- url     : https://prove2.me/theorems/de5d524d-ffbd-5362-bdf2-2cf7663ca9a6
-- title:
--   Correctness and running time of the scheduler resume table
-- statement:
--   If the saved continuation appears after $k$ smaller entries, the resume table jumps to it in exactly $2k+3$ arithmetic steps. It preserves both memory banks and all registers except natural register 55.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_d5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerControl

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem resumeDispatchCode_correct (leading : List ArithmeticInstruction) (before after : List ℕ)
    (target : ℕ) (s : ArithmeticState) (hp : s.pc = leading.length) (hh : s.halted = false)
    (hSaved : s.nr 54 = target) (hBefore : ∀ t ∈ before, t < target) :
    let p := leading ++ resumeDispatchCode leading.length (before ++ target :: after)
    let u := (arithmeticStep p)^[2 * before.length + 3] s
    u.pc = target ∧ u.halted = false ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
      u.rr = s.rr ∧ ∀ r ≠ 55, u.nr r = s.nr r := by sorry

end AdaptiveRefresh.Main.Reduction
