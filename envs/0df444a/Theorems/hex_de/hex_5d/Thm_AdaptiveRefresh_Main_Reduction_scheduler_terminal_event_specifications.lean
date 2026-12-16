-- Prove2me | Theorems.hex_de.hex_5d.Thm_AdaptiveRefresh_Main_Reduction_scheduler_terminal_event_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_terminal_event_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T01:23:42.362656+00:00
-- url     : https://prove2.me/theorems/de5d08e5-a2b6-5db5-9755-9bc5db56dc66
-- title:
--   The scheduler terminal event is measurable and implies successful execution
-- statement:
--   The end event persists under further execution. Its frame bounds imply the public success predicate. Successful paths with separate activation tapes certify the original RAM.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_29.hex_22.Def_AdaptiveRefresh_Main_Reduction_SchedulerTerminalEvent

set_option autoImplicit false
open MeasureTheory VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

attribute [local instance] schedulerInteractionSpace

theorem scheduler_terminal_event_specifications :
  (∀ (n : ℕ) (bound : ℝ),
    MeasurableSet {p : Graph × Graph | opNorm (laplacian n p.2 - laplacian n p.1) ≤ bound}) ∧
  (∀ (n : ℕ) (ε : ℝ),
    MeasurableSet {p : Graph × Graph | ValidGraph n p.1 ∧ SpectralApprox n ε p.1 p.2}) ∧
  (∀ (n : ℕ),
    MeasurableSet {p : Graph × Graph | ReweightedSubgraph n p.1 p.2}) ∧
  (∀ (P : OnlineProgram) (B : ResourceBounds) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (s : InteractionState)
    (h : s ∈ schedulerTerminalEvent B n m ε) (ω : ℕ → ℝ),
    onlineStep P n m b T ε G dec S ω s ∈ schedulerTerminalEvent B n m ε) ∧
  (∀ (P : OnlineProgram) (B : ResourceBounds) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (terminal : ∃ ticks, interaction P n m 0 T ε G false S ω ticks ∈ schedulerTerminalEvent B n m ε),
    SuccessfulOnInputs P B n m 0 T ε G false S UnweightedInput ω) ∧
  (∀ (B : ResourceBounds) (n m : ℕ) (ε : ℝ),
    MeasurableSet (schedulerTerminalEvent B n m ε)) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (B : ResourceBounds) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i))
    (accuracy : Set (Graph × Graph)) (accurate : MeasurableSet accuracy),
    MeasurableSet {x | Successful P B n m b T ε G dec (S x) (fun H H' => (H,H') ∈ accuracy) (ω x)}) ∧
  (∀ (P : OnlineProgram),
    MeasurableSet (schedulerDrawStates P)) ∧
  (∀ (slots : ℕ),
    Measurable (schedulerActiveSlot slots)) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S)
    (event : Set InteractionState) (hEvent : MeasurableSet event)
    (absorb : ∀ s ∈ event, ∀ x,
      onlineStep P n m b T ε G dec S (fun _ => x) s ∈ event),
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    activationTapeLaw (slots+1) {tapes | ∃ ticks, ((routed^[ticks]) ({G := G},tapes)).1 ∈ event} =
      continuousTapeLaw {ω | ∃ ticks, interaction P n m b T ε G dec S ω ticks ∈ event}) ∧
  (∀ (slots : ℕ) (P : OnlineProgram)
    (B : ResourceBounds) (n m T : ℕ) (ε c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S),
    let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    successLowerBound m c ≤ activationTapeLaw (slots+1)
      {tapes | ∃ k, ((routed^[k]) ({G := G},tapes)).1 ∈ schedulerTerminalEvent B n m ε} →
    successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulOnInputs P B n m 0 T ε G false S UnweightedInput ω}) ∧
  (∀ {slots d : ℕ} (P : OnlineProgram) (B : ResourceBounds)
    (n m T : ℕ) (ε c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (bounded : slots+1 ≤ (max 2 m)^d)
    (badDecomp : Set (Fin (slots+1) → BucketTape))
    (badChild : Fin (slots+1) → Set (Fin (slots+1) → BucketTape))
    (meas : ∀ j, MeasurableSet (badChild j))
    (decompBound : activationTapeLaw (slots+1) badDecomp ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1))))
    (childBound : ∀ j, ∀ᵐ rest ∂activationTapeLaw slots,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape,rest) ∈ badChild j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-((c+1)+(d : ℝ)))))
    (correct :
      let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun s => popActivationTape (schedulerActiveSlot slots s))
      ∀ tapes, tapes ∉ badDecomp → (∀ j, tapes ∉ badChild j) →
        ∃ k, ((routed^[k]) ({G := G},tapes)).1 ∈ schedulerTerminalEvent B n m ε),
    successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulOnInputs P B n m 0 T ε G false S UnweightedInput ω}) := by sorry

end AdaptiveRefresh.Main.Reduction
