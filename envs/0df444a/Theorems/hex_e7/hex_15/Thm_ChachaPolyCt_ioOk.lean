-- Prove2me | Theorems.hex_e7.hex_15.Thm_ChachaPolyCt_ioOk
-- name    : ChachaPolyCt.ioOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:30:37.862391+00:00
-- url     : https://prove2.me/theorems/e715a061-618e-534a-b54d-24a73f1e4efe
-- title:
--   musl read and write — each makes one system call and runs in constant time
-- statement:
--   For every deterministic kernel `k` (`KernelOk`), `IoOk (kernelProgram k)` (bundle `ChachaPolyCt_Sys`): two constant-time contracts (`CtCall`), each with the argument registers and return address public (and a return site of the call: one of `returnSites`, with `sp` 16-byte aligned), the buffer below $2^{48}$, and an AAPCS64 return with memory changed only in the buffer (for `read`) and the stack used, every permission kept.
--   - `read(0, buf, n)`, standard input open at the public offset `off`, the buffer writable: copies the next `readCount` bytes of standard input ($\min(n, \mathtt{0x7ffff000}, |\mathrm{stdin}| - \mathit{off})$) to `buf`, returns that count and advances the offset; nothing else in the operating system changes. The bytes read are secret afterwards; the count is public (standard input's length is).
--   - `write(1, buf, n)`, standard output open for writing, the bytes readable: appends the first $\min(n, \mathtt{0x7ffff000})$ bytes to the output trace and returns their number; memory is unchanged. The bytes may be secret: the comparison of two runs erases written values.
-- source:
--   musl 1.2.5 (https://musl.libc.org/releases/musl-1.2.5.tar.gz), src/unistd/read.c, src/unistd/write.c

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys

open ChachaPolyCt

theorem ChachaPolyCt.ioOk :
    ∀ k, KernelOk k → IoOk (kernelProgram k) := by
  sorry
