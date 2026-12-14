-- Prove2me | Theorems.hex_fc.hex_87.Thm_Atlas500_B_fp_clip_len
-- name    : Atlas500.B.fp_clip_len
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:48:45.515895+00:00
-- url     : https://prove2.me/theorems/fc8748ef-add0-5d64-bba5-6b94a9b9a402
-- title:
--   An FP output can be clipped to another FP output's length
-- statement:
--   The Atlas output stream is write-only: a machine appends bits to `revOutput`, and no machine — itself included — can ever read them back. Two consequences block reductions. A subroutine's answer cannot be used as data, and a subroutine's answer cannot even be *measured*: its length is as unreachable as its bits.
--
--   This statement removes both obstacles. For `f` and `h` in `FP`, the function
--   $$w \mapsto f(w)_{<|h(w)|} \mathbin{+\mkern-10mu+} \texttt{false}^{\,|h(w)| - |f(w)|}$$
--   — the output of `f` cut or `false`-padded to exactly `|h(w)|` bits — is again in `FP`.
--
--   The construction never reads a stream. It uses two complementary transformations of a transition table, both of which act only on printing steps:
--
--   - **tally**: each bit the machine would print instead writes a nonblank cell on a spare tape and advances that head. After the run the spare tape is nonblank in exactly the positions `0, …, |h(w)|-1`: the length of the output has become a measurable object, a *gauge*.
--   - **gate**: the machine prints a bit only while the cell under the gauge head is nonblank, and that head advances once per printed bit. Printing therefore stops after exactly `|h(w)|` bits.
--
--   One machine runs five stages: copy the input onto the second machine's input tape; tally the second machine; rewind the gauge head to position `0`; gate the first machine by the gauge; and print one `false` per cell of the gauge that is left over. The width is exactly `|h(w)|` whatever the two machines do.
-- source:
--   Closure of polynomial time under clipping an output to another output's length, in the Atlas multi-tape machine model of Atlas500/GroupB/Models.lean, where the output stream is write-only. Standard sequential-composition construction, cf. C. Papadimitriou, Computational Complexity, 1994, Section 2.3.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
open Atlas500.B

theorem Atlas500.B.fp_clip_len (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => (f w).take (h w).length
      ++ List.replicate ((h w).length - (f w).length) false) := by
  sorry
