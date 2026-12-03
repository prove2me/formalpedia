-- Prove2me | Theorems.hex_dd.hex_a2.Thm_ExactPatternStream_ImplementationProof_text_group_visit
-- name    : ExactPatternStream.ImplementationProof.text_group_visit
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:47:20.171494+00:00
-- url     : https://prove2.me/theorems/dda2d643-268a-5684-b6d3-057bd7bfeead
-- title:
--   Text-row evaluation from the indexed group contract
-- statement:
--   Fix $P,T$ with $1\le m\le n\le 2m$ and $n\ge3$. Suppose the counted row occurs at its designated program address, $2L<2^w$ for the run limit $L$, and $4n<2^w$. If the group routine processes every valid indexed text child of every active row, then each row visited by the next public text symbol realizes the prescribed transition between its old and new packed meanings, with the designated arena and continuation address.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.TextPassVisitKernel, declaration text_group_visit.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader Dispatch

theorem ExactPatternStream.ImplementationProof.text_group_visit {σ w p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (hn : 3≤ T.length)
    (Q : Program) (ω : Tape w) (body : ℕ→Program) (e : ℕ)
    (place : ∀ t<(countedGroupRow body e).length,Q[e+t]?=(countedGroupRow body e)[t]?)
    (limit : ℕ) (signed : 2*limit<2^w) (large : 4*T.length<2^w) :
    let B:=seededBuild P T s
    let h:=topIndex B
    let base:=promotionHeapBase w σ P.length
    let arena:=trainedParentArena w σ P.length T.length B h
    let meaning:=countedTextMeaning P T s w
    (∀ i,(live : i< h) → let L:=lvl B i
      ∀ k (valid : k< L.T.length),
      GroupChildKernelAt s Q ω T.length base i (trainedPayloadStart σ P.length T.length B i) e
        (e+(body e).length) L L.T L.AT (lvl B (i+1)).T k valid arena) →
    ∀ j (hj : j< T.length) ls f rest x tot,
      let mix:=mixedTextMeaning (meaning j) (meaning (j+1))
      TextVisit limit (publicTextPacketState P T s a j).1 (.raw T[j].val) ls (f::rest) (some x) tot →
      TextRowEvaluatorBetween Q ω σ P.length T.length base h limit e (e+(countedGroupRow body e).length)
        (trainedCounts B) (fun i=>(lvl B i).w)
        (TextPackedRows σ P.length T.length base h (trainedCounts B) (fun i=>(lvl B i).w) (mix ls.length))
        (TextPackedRows σ P.length T.length base h (trainedCounts B) (fun i=>(lvl B i).w) (mix (ls.length+1)))
        arena ls f rest x tot := by sorry
