-- Prove2me | Theorems.hex_fb.hex_55.Thm_ExactPatternStream_ImplementationProof_pattern_quiet_core
-- name    : ExactPatternStream.ImplementationProof.pattern_quiet_core
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:35:51.893431+00:00
-- url     : https://prove2.me/theorems/fb55774d-1594-5bf7-8080-1876c0616d0b
-- title:
--   One learned pattern step without a new level lock
-- statement:
--   Let $P,T$ be the pattern and text, with lengths $1\le m\le n\le 2m$, $n\ge 3$, over an alphabet of size $\sigma\le n^k$. The machine uses words of $w=c_w\ell(n)$ bits.
--
--   At a pattern position $j<m$, assume the machine is at the designated read with the abstract and physical prefix states in agreement. The top level is positive, the row meanings, cursor and arena are valid, and the row routine handles each visited child. If the training sweep reports no new level lock on $P[j]$, then processing this word gives the required pattern-word result for prefix $j+1$.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.AlternatePatternStep, declaration pattern_quiet_core.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem ExactPatternStream.ImplementationProof.pattern_quiet_core (k : ℕ) : ∃ C : ℕ,∀ {σ w j : ℕ} {Q : Program}
    (P T : List (Fin σ)) (s : Seeds σ P.length) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (twice : T.length≤2*P.length) (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (wide : C*ell T.length≤ w)
    (hj : j< P.length) (row : ℕ→Program) (sites : PatternWordSites Q row) (ω : Tape w) (c : Config w) (pc : c.pc=3310)
    (a : ZMod (residualPrime T.length P.length σ : ℕ)) (meaning : ℕ→TextRowMeaning LaneMemory)
    (child : PatternChildKernels P T s a ω Q row meaning)
    (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters (residualPrime T.length P.length σ : ℕ))
    (payload : ℕ→List Bool) (initial : ℕ→ℕ),
    let p : ℕ:=residualPrime T.length P.length σ
    letI : NeZero p:=⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    publicPatternState P T s a j=.reading fs rows top → 0< top.index →
    PatternReadRegisters P a top c → PatternPassStorage P T s top.index c payload initial →
    PromotionRowCursor σ P.length p ω a top.index c.coinPos → PatternRowFields P T s (meaning j) fs payload →
    c.written⊆trainedParentArena w σ P.length T.length (seededBuild P T s) top.index →
    (trainSweep a fs top.probe top.digest P[j].val).2.2.2=false →
    PatternWordResult P T s a ω Q row (meaning (j+1)) j c := by sorry
