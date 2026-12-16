-- Prove2me | Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_child_input_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T23:36:27.850156+00:00
-- url     : https://prove2.me/theorems/f2bf8bf3-7df3-5972-84cc-f7c2ec617d26
-- title:
--   Correctness of the child input instructions and input array invariants
-- statement:
--   A compiled input read reproduces the standalone child instruction. The physical array invariants survive framed changes, and the row-copy blocks produce the needed initial fields.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private readChildArray from Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_child_input_specifications :
  (∀ (leading trailing child : OnlineProgram) (coord pc dst addr : ℕ)
    (update bank : Bool) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (fetch : child[pc]? = some (childInputOp update bank dst addr)) (hd : s.done = false)
    (hl : s.machine.halted = false) (hp : s.machine.pc = schedulerChildEntry leading.length child pc),
    let base := childInputBase update bank
    let cost := if s.machine.nr (childReg addr) < s.machine.nr (base+4) then 4 else 2
    let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[cost] s
    t.machine.pc = schedulerChildEntry leading.length child (pc+1) ∧
      t = {s with machine := t.machine, work := s.work+cost} ∧
      activeChildState t.machine (pc+1) = readChildArray s.machine (pc+1) update bank dst addr ∧
      ChildRunFrame s.machine t.machine ∧ t.machine.nr 40 = s.machine.nr 40 ∧
      (∀ i < cost, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        schedulerChildEntry leading.length child pc ≤ q.machine.pc ∧
        q.machine.pc < schedulerChildEntry leading.length child (pc+1))) ∧
  (∀ {α : Type*} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values) (i : ℕ) (zero : α),
    (if i < len then mem (base+i) else zero) = values[i]?.getD zero) ∧
  (∀ {α : Type*} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values),
    List.ofFn (fun i : Fin len => mem (base+i.val)) = values) ∧
  (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr j + s.nr (j+4) → t.nm i = s.nm i)
    (real : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr j + s.nr (j+4) → t.rm i = s.rm i),
    ChildInputArrays t n m η G msg) ∧
  (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr 56 → t.nm i = s.nm i)
    (real : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr 56 → t.rm i = s.rm i),
    ChildInputArrays t n m η G msg) ∧
  (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ i < s.nr 56, t.nm i = s.nm i) (real : ∀ i < s.nr 56, t.rm i = s.rm i),
    ChildInputArrays t n m η G msg) ∧
  (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg) (f : ChildRunFrame s t),
    ChildInputArrays t n m η G msg) ∧
  (∀ (leading trailing child : OnlineProgram)
    (coord pc dst addr : ℕ) (update bank : Bool)
    (n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (fetch : child[pc]? = some (childInputOp update bank dst addr))
    (hd : s.done = false) (hl : s.machine.halted = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc)
    (alive : ch.done = false) (mach : ch.machine = activeChildState s.machine pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message),
    ∃ ticks ≤ 4,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := onlineStep child cn cm cb cT η childG childDec childS childTape ch
      t = {s with machine := t.machine, work := s.work+ticks} ∧
      t.machine.pc = schedulerChildEntry leading.length child c.machine.pc ∧
      activeChildState t.machine c.machine.pc = c.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.machine.nr 40 = s.machine.nr 40 ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        schedulerChildEntry leading.length child pc ≤ q.machine.pc ∧
        q.machine.pc < schedulerChildEntry leading.length child (pc+1))) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep appendChildEdgeCode)^[9] s
    let a := s.nr 25
    let b := s.nr 26
    t.pc = 9 ∧ t.halted = false ∧ t.nr 25 = a+3 ∧ t.nr 26 = b+1 ∧
      t.nm = Function.update (Function.update (Function.update s.nm a (s.nr 13)) (a+1) (s.nr 14))
        (a+2) (s.nr 15) ∧ t.rm = Function.update s.rm b (s.rr 14) ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 8 → j ≠ 25 → j ≠ 26 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (n m : ℕ) (η : ℝ) (G : Graph)
    (hnLen : s.nr 21 = 3*G.length+3) (hrLen : s.nr 22 = G.length+1)
    (hn : s.nm (s.nr 17) = n) (hm : s.nm (s.nr 17+1) = m)
    (hg : s.nm (s.nr 17+2) = G.length) (hη : s.rm (s.nr 18) = η)
    (rows : ∀ j : Fin G.length,
      s.nm (s.nr 17+(3*j.val+3)) = G[j].id ∧
      s.nm (s.nr 17+(3*j.val+4)) = G[j].u ∧
      s.nm (s.nr 17+(3*j.val+5)) = G[j].v ∧ s.rm (s.nr 18+(j.val+1)) = G[j].weight)
    (emptyN : s.nr 23 = 0) (emptyR : s.nr 24 = 0)
    (space : ∀ j, 17 ≤ j → j ≤ 20 → s.nr j + s.nr (j+4) ≤ s.nr 56),
    ChildInputArrays s n m η G ([],[])) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (parents : List ℕ) (a : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (hu : s.nr 14 < parents.length) (hv : s.nr 15 < parents.length),
    let t := (arithmeticStep projectCachedRowCode)^[6] s
    let u := parents[s.nr 14]
    let v := parents[s.nr 15]
    cachedRow t = {cachedRow s with u := u,v := v} ∧ t.pc = 6 ∧ t.halted = false ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (sep : s.nr 25+s.nr 30 ≤ s.nr 28),
    let t := (arithmeticStep copyBirthFieldsCode)^[7*s.nr 30+3] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 25 = s.nr 25+s.nr 30 ∧
      t.nr 28 = s.nr 28+s.nr 29*s.nr 30 ∧ t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 13 → j ≠ 25 → j ≠ 28 → j ≠ 30 → t.nr j = s.nr j) ∧
      ∀ i, t.nm i = if s.nr 25 ≤ i ∧ i < s.nr 25+s.nr 30
        then s.nm (s.nr 28+s.nr 29*(i-s.nr 25)) else s.nm i) := by sorry

end AdaptiveRefresh.Main.Reduction
