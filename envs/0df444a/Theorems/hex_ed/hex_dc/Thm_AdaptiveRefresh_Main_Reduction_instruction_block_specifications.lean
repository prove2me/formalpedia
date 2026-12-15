-- Prove2me | Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
-- name    : AdaptiveRefresh.Main.Reduction.instruction_block_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T20:52:17.910727+00:00
-- url     : https://prove2.me/theorems/eddcae4f-61ed-585b-acdd-5ba90eae9fd5
-- title:
--   Correctness of relocating and embedding instruction blocks
-- statement:
--   Translating a block's branch destinations preserves its instruction trace until exit. An embedded arithmetic block reproduces that trace within the online program.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

open private shiftPC eraseOnline from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

namespace AdaptiveRefresh.Main.Reduction

theorem instruction_block_specifications :
  (∀ (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc < block.length),
    arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s)) ∧
  (∀ (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) ∧
  (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hdone : s.done = false) (hhalt : s.machine.halted = false)
    (hpc : s.machine.pc < block.length),
    onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length (arithmeticStep block s.machine)
          work := s.work + 1}) ∧
  (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).pc < block.length)
    (hhalt : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω)^[steps]
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
          work := s.work + steps}) ∧
  (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (hh : s.halted = true) (k : ℕ),
    (arithmeticStep block)^[k] s = s) ∧
  (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false),
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false) ∧
  (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false),
    ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length) ∧
  (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) ∧
  (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps}) ∧
  (∀ (x y : ℕ) (op : OnlineInstruction),
    relocateOnline x (relocateOnline y op) = relocateOnline (x+y) op) ∧
  (∀ (x y : ℕ) (op : ArithmeticInstruction),
    relocateBranch x (relocateBranch y op) = relocateBranch (x+y) op) ∧
  (∀ (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hpc : s.machine.pc < block.length),
    onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
        n m b T ε G dec S ω (relocateInteraction leading.length s) =
      relocateInteraction leading.length (onlineStep block n m b T ε G dec S ω s)) ∧
  (∀ (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (steps : ℕ)
    (hpc : ∀ i < steps, ((onlineStep block n m b T ε G dec S ω)^[i] s).machine.pc < block.length),
    (onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
      n m b T ε G dec S ω)^[steps] (relocateInteraction leading.length s) =
      relocateInteraction leading.length ((onlineStep block n m b T ε G dec S ω)^[steps] s)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hd : ((onlineStep P n m b T ε G dec S ω)^[steps] s).done = false)
    (hh : ((onlineStep P n m b T ε G dec S ω)^[steps] s).machine.halted = false),
    ∀ i < steps, ((onlineStep P n m b T ε G dec S ω)^[i] s).machine.pc < P.length) ∧
  (∀ (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (steps : ℕ)
    (hd : ((onlineStep block n m b T ε G dec S ω)^[steps] s).done = false)
    (hh : ((onlineStep block n m b T ε G dec S ω)^[steps] s).machine.halted = false),
    (onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
      n m b T ε G dec S ω)^[steps] (relocateInteraction leading.length s) =
      relocateInteraction leading.length ((onlineStep block n m b T ε G dec S ω)^[steps] s)) := by sorry

end AdaptiveRefresh.Main.Reduction
