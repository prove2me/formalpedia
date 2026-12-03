-- Prove2me | Theorems.hex_fb.hex_d3.Thm_ExactPatternStream_ImplementationProof_public_pattern_event_position
-- name    : ExactPatternStream.ImplementationProof.public_pattern_event_position
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:47:31.071198+00:00
-- url     : https://prove2.me/theorems/fbd3cf47-b561-5f42-9499-b20480540048
-- title:
--   A training tick identifies a consecutive interval of parse events
-- statement:
--   After $j<|P|$ pattern characters, suppose the training state is ready to read the next symbol $x$. At its current top level, the canonical event stream separates into the events already seen, the leaf for $x$ followed by the events delivered by the row sweep, and the remaining suffix. Folding the previously seen completions reconstructs the stored probe. Folding the previously seen leaves reconstructs the residual fingerprint. The current width is the canonical width of this level.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, section 9, Lemma 9.2, pp. 27–29 (PDF pp. 28–30). Derived implementation result in Stage.TrainingPrefixPosition, declaration public_pattern_event_position.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch MachineProof

theorem ExactPatternStream.ImplementationProof.public_pattern_event_position {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (j : ℕ) (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    let B:=seededBuild P T seed
    let L:=lvl B top.index
    let x:=P[j].val
    let packet:=(packetSweep fs (some (.raw x))).2
    state=.reading fs rows top → top.index≤ topIndex B ∧ top.width=L.w ∧ ∃ seen later : TrainingEvents,
      patternTail L=seen++(.leaf (.one (.sym x))::(packet.trace++later)) ∧
      top.probe=(seen.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L)) ∧
      top.digest=(seen.map LevelEvent.leaf?).foldl (patternStep a) (0,0) := by sorry
