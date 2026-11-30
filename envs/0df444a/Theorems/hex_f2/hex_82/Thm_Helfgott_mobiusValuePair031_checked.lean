-- Prove2me | Theorems.hex_f2.hex_82.Thm_Helfgott_mobiusValuePair031_checked
-- name    : Helfgott.mobiusValuePair031_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T23:48:34.10617+00:00
-- url     : https://prove2.me/theorems/f2825f5b-40f7-430d-90ce-646fab674e2c
-- title:
--   Mobius factor certificate on [507904, 524288)
-- statement:
--   For the fixed candidate Möbius table through 1200000, every prime-flag, prime-factor and Möbius recurrence check succeeds for integers $n$ with $507904\le n<524288$. These are finite arithmetic checks; with the other interval certificates and the proved soundness theorem, they identify the complete candidate table with the Möbius function.
-- source:
--   Original finite arithmetic certificate toward O. Ramare, From explicit estimates for primes to explicit estimates for the Mobius function, Acta Arithmetica 157 (2013), section 9, Lemma 9.1. https://www.impan.pl/shop/en/publication/transaction/download/product/82991. Fixed integer tables and kernel-checked interval computations for the Helfgott minor-arc Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
open Helfgott

namespace Helfgott

theorem mobiusValuePair031_checked : mobiusTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1200001 9 507904 (MobiusCertTree.branch mobiusTableBlock062 mobiusTableBlock063) = true := by sorry

end Helfgott
