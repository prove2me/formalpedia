-- Prove2me | Theorems.hex_ea.hex_65.Thm_Atlas500_B_fp_tuple2
-- name    : Atlas500.B.fp_tuple2
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T17:55:58.334346+00:00
-- url     : https://prove2.me/theorems/ea659bc6-6801-5113-8024-0901bb52db0b
-- title:
--   A tuple of FP outputs is FP
-- statement:
--   Every machine in this model is handed its input as a `tuple`, and `tuple` is self-delimiting: each field is preceded by its length in unary. A reduction that wants to call a machine must therefore *build* a tuple, which means it must know how long each field is — and the fields it wants to pass are the outputs of other machines, printed on a stream that nothing can read or measure.
--
--   This statement closes that gap. If `f` and `g` are in `FP`, so is
--   $$w \mapsto \texttt{tuple}\,[f(w),\, g(w)] = \texttt{frame}(f(w)) \mathbin{+\mkern-10mu+} \texttt{frame}(g(w)).$$
--
--   The length of a field is obtained without reading anything. The machine for `f` is run with its printing *tallied*: each bit it would print instead writes a nonblank cell on a spare tape and advances that head. The spare tape then has exactly `|f(w)|` nonblank cells, so after rewinding its head a final stage can print one `true` per cell — which is `unary |f(w)|`, the header `frame` requires. Concatenating `unary |f(w)|`, the separator `false` and `f(w)` itself gives `frame (f w)`, and two frames in sequence give the tuple.
--
--   Together with closure under composition this makes reductions expressible: a machine may now build an input for another machine, call it, and use what it returns.
-- source:
--   Closure of polynomial time under tupling of outputs, in the Atlas multi-tape machine model of Atlas500/GroupB/Models.lean, where the output stream is write-only. Standard sequential-composition construction, cf. C. Papadimitriou, Computational Complexity, 1994, Section 2.3.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
open Atlas500.B

theorem Atlas500.B.fp_tuple2 (f g : Word → Word) (hf : FP f) (hg : FP g) :
    FP (fun w => tuple [f w, g w]) := by
  sorry
