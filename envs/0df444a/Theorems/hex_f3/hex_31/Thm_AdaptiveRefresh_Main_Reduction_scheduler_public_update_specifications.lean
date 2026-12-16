-- Prove2me | Theorems.hex_f3.hex_31.Thm_AdaptiveRefresh_Main_Reduction_scheduler_public_update_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_public_update_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T07:29:28.215836+00:00
-- url     : https://prove2.me/theorems/f331981f-c55d-57ec-98ac-5da3ed888a44
-- title:
--   Public output, update delivery, and termination at the unweighted input boundary
-- statement:
--   The public yield exposes one snapshot and preserves the draw history. The delivered update either retains a valid unweighted graph and forwards the update to the decomposer, or stops on a nonunit input.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_75.hex_d0.Def_AdaptiveRefresh_Main_Reduction_SchedulerPublicUpdate

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_public_update_specifications :
  (∀ (base resume : ℕ) (regs : List (Bool × ℕ)),
    (schedulerPublishCode base resume regs)[0]? = some .yield) ∧
  (∀ (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (resume n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (running : s.done = false) (live : s.machine.halted = false),
    let P := pre ++ schedulerPublishCode pre.length resume regs ++ post
    let t := onlineStep P n m 0 T ε G false S ω s
    t.outputs = s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] ∧
    t.work = s.work+1 ∧ t.history.2.2 = s.history.2.2) ∧
  (∀ (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (resume n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (running : s.done = false) (live : s.machine.halted = false),
    let P := pre ++ schedulerPublishCode pre.length resume regs ++ post
    let t := onlineStep P n m 0 T ε G false S ω s
    let reply := S (pausedYield P n m 0 T ε G false ω s).history
    t.machine = {s.machine with pc := pre.length+1} ∧
      (t.done = false → t.message = reply ∧ deliver n m 0 false s.G reply = some t.G)) ∧
  (∀ (P pre post : OnlineProgram) (resume n m T slots : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G prior : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (id u v : ℕ) (w : ℝ) (msg : s.message = ([0,id,u,v],[w])) (nonunit : w ≠ 1)
    (delivered : deliver n m 0 false prior s.message = some s.G),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    let ticks := if w ≤ 1 then 8 else 7
    let t := (routed^[ticks] (s,tapes)).1
    t.machine.halted = true ∧ ¬ UnweightedInput t.G ∧ t.outputs = s.outputs) ∧
  (∀ (P pre post : OnlineProgram) (resume n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1),
    let guardTicks := if add then 7 else 3
    let t := (onlineStep P n m 0 T ε G false S ω)^[guardTicks+1] s
    t = {s with machine := t.machine,work := s.work+(guardTicks+1)} ∧
    t.machine.pc = pre.length+10 ∧ t.machine.halted = false ∧
    t.machine.nr 1 = 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 56 = s.machine.nr 56 ∧ t.machine.nr 57 = s.machine.nr 57 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ≠ 1 → j ≠ 8 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 13 → j ≠ 14 → t.machine.rr j = s.machine.rr j)) ∧
  (∀ (pre post : OnlineProgram) (n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    {old : EncodedUpdate} (input : ChildInputArrays s.machine n m φ G old)
    (separateN : s.machine.nr 17+s.machine.nr 21 ≤ s.machine.nr 19)
    (separateR : s.machine.nr 18+s.machine.nr 22 ≤ s.machine.nr 20)
    (roomN : s.machine.nr 19+4 ≤ s.machine.nr 56)
    (roomR : s.machine.nr 20+1 ≤ s.machine.nr 56)
    (add : Bool) (id u v : ℕ) (w : ℝ) (msg : s.message = forwardedMessage add id u v w),
    let P := pre ++ decomposerUpdateSetup pre.length ++ post
    let ticks := if add then 41 else 24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+21 ∧ t.machine.halted = false ∧
      ChildInputArrays t.machine n m φ G s.message ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 23 → j ≠ 24 →
        t.machine.nr j = s.machine.nr j) ∧
      (∀ i, i < s.machine.nr 19 ∨ s.machine.nr 19+4 ≤ i → t.machine.nm i = s.machine.nm i) ∧
      (∀ i, i ≠ s.machine.nr 20 → t.machine.rm i = s.machine.rm i) ∧
      (∀ j ≠ 13, t.machine.rr j = s.machine.rr j)) ∧
  (∀ (P pre post : OnlineProgram) (resume slots n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G prior : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false)
    (priorValid : ValidGraph n prior) (capacity : prior.length ≤ m) (unit : UnweightedInput prior)
    (deliverIfLive : s.done = false → deliver n m 0 false prior s.message = some s.G),
    (∃ ticks, let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)).1
      (t.done = true ∨ t.machine.halted = true ∧ ¬UnweightedInput t.G) ∧ t.outputs = s.outputs) ∨
    (s.done = false ∧ ValidGraph n s.G ∧ s.G.length ≤ m ∧ UnweightedInput s.G ∧
      ∃ add id u v, s.message = forwardedMessage add id u v 1)) := by sorry

end AdaptiveRefresh.Main.Reduction
