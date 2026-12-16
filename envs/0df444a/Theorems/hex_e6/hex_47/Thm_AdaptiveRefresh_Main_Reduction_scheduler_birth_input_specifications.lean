-- Prove2me | Theorems.hex_e6.hex_47.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_input_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_birth_input_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T09:13:26.38671+00:00
-- url     : https://prove2.me/theorems/e647df0f-450c-506c-bba1-e62aecd7c3a6
-- title:
--   The birth handler loads exactly the new piece's RAM input
-- statement:
--   Copy the parked parent labels and edge data, assign unit weights, and keep the initial and update arrays inside the space reserved for the new child.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_1e.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerBirthInput

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private birthNaturalInputCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

theorem scheduler_birth_input_specifications :
  (∀ {start labels edges reserved : ℕ}
    (room : start+childInputCells labels edges ≤ reserved),
    start+(3+3*edges) ≤ reserved ∧ start+(1+edges) ≤ reserved ∧
      (start+(3+3*edges)+4)+labels ≤ reserved) ∧
  (∀ {base endAt labels : ℕ} {s t : ArithmeticState}
    (block : SchedulerBirthInputBlock base endAt labels s)
    (registers : ∀ j, 17 ≤ j → j ≤ 24 → t.nr j = s.nr j),
    SchedulerBirthInputBlock base endAt labels t) ∧
  (∀ (pre post : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (room : s.machine.nr 58+childInputCells (s.machine.nr 10) (s.machine.nr 11) ≤ s.machine.nr 28),
    let P := pre ++ schedulerBirthCode pre.length ++ post
    let initial := {s.machine with pc := 0}
    let natural := (arithmeticStep (birthNaturalInputCode 0))^[7*initial.nr 10+21*initial.nr 11+39] initial
    let ticks := 7*s.machine.nr 10+26*s.machine.nr 11+43
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+(schedulerBirthCode pre.length).length ∧ t.machine.halted = false ∧
    t.machine.nm = natural.nm ∧ t.machine.nr 12 = s.machine.nr 12 ∧
    (∀ j, j ≠ 11 → j ≠ 12 → t.machine.nr j = natural.nr j) ∧
    (∀ i, t.machine.rm i = if s.machine.nr 58+1 ≤ i ∧ i < s.machine.nr 58+1+s.machine.nr 11 then 1 else natural.rm i) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j ≥ 64, t.machine.nr j = s.machine.nr j ∧ t.machine.rr j = s.machine.rr j)) ∧
  (∀ (pre post : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (parents : List ℕ) (piece : Graph)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece),
    let P := pre ++ schedulerBirthCode pre.length ++ post
    let ticks := 7*s.machine.nr 10+26*s.machine.nr 11+43
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+(schedulerBirthCode pre.length).length ∧ t.machine.halted = false ∧
    ChildInputArrays t.machine parents.length piece.length (s.machine.rm (s.machine.nr 57)) piece ([],[]) ∧
    ChildArray t.machine.nm (t.machine.nr 19+4) parents.length parents ∧
    t.machine.nr 27 = s.machine.nr 27 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells parents.length piece.length ∧
    (∀ i, s.machine.nr 56 ≤ i → t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    (∀ j, j ∈ ([1,2,38,40,41,57,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j ≥ 64, t.machine.nr j = s.machine.nr j ∧ t.machine.rr j = s.machine.rr j) ∧
    t.machine.nr 28 = s.machine.nr 28+(parents.length+piece.length)*(3*s.machine.nr 12) ∧
    (∀ i < s.machine.nr 58, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    t.machine.nr 19+4+parents.length ≤ t.machine.nr 56 ∧ s.machine.nr 58 ≤ t.machine.nr 19 ∧
    SchedulerBirthInputBlock (s.machine.nr 58) (s.machine.nr 58+childInputCells parents.length piece.length)
      parents.length t.machine) := by sorry

end AdaptiveRefresh.Main.Reduction
