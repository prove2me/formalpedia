-- Prove2me | Theorems.hex_e8.hex_93.Thm_ssc_tm_prepare_frame
-- name    : ssc_tm_prepare_frame
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:03.449528+00:00
-- url     : https://prove2.me/theorems/e8935819-c455-5bb8-8232-9dacb20a13fd
-- title:
--   Building a protected work tape for a vertex call
-- statement:
--   Starting with a nonblank source and an adjacent marked unary margin of width b, one fixed single-tape machine writes a duplicate and clears b cells before it. It stops at the copy in exactly n(2(n+b)+6)+2+2b transitions.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, D.1, protected vertex calls

import Definitions.hex_ba.hex_24.Def_SscCallFrame

theorem ssc_tm_prepare_frame (word left : List Ssc.Symbol) (b : ℕ) (base : ℤ)
    (clean : Ssc.Symbol.blank∉word) (stop : word.headD .blank≠Ssc.Symbol.zero) :
    let n := word.length
    let start := Ssc.copyCfg 0 .blank left (word++ .blank::List.replicate b .zero++List.replicate n .blank) base
    let finish := Ssc.clearCfg 0 (List.replicate b .blank++ .blank::word.reverse++left) word (base+n+1+b)
    let t := n*(2*(n+b)+6)+2+2*b
    Ssc.Segment Ssc.frameMachine base (base+2*n+b+1) (Ssc.liftPos (Ssc.firstLabel 1) start) t
      (Ssc.liftPos (Ssc.secondLabel 35) finish) ∧
      Turing.TM0.step Ssc.frameMachine (Ssc.liftPos (Ssc.secondLabel 35) finish).1=none := by sorry
