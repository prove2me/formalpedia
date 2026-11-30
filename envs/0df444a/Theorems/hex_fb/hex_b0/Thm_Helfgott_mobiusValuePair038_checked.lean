-- Prove2me | Theorems.hex_fb.hex_b0.Thm_Helfgott_mobiusValuePair038_checked
-- name    : Helfgott.mobiusValuePair038_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T00:12:03.641093+00:00
-- url     : https://prove2.me/theorems/fbb08da2-9b01-4984-af3d-10ec9a487841
-- title:
--   Mobius factor certificate on [622592, 638976)
-- statement:
--   For the fixed candidate Möbius table through 1200000, every prime-flag, prime-factor and Möbius recurrence check succeeds for integers $n$ with $622592\le n<638976$. These are finite arithmetic checks; with the other interval certificates and the proved soundness theorem, they identify the complete candidate table with the Möbius function.
-- source:
--   Original finite arithmetic certificate toward O. Ramare, From explicit estimates for primes to explicit estimates for the Mobius function, Acta Arithmetica 157 (2013), section 9, Lemma 9.1. https://www.impan.pl/shop/en/publication/transaction/download/product/82991. Fixed integer tables and kernel-checked interval computations for the Helfgott minor-arc Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
open Helfgott

namespace Helfgott

theorem mobiusValuePair038_checked : mobiusTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1200001 9 622592 (MobiusCertTree.branch mobiusTableBlock076 mobiusTableBlock077) = true := by sorry

end Helfgott
