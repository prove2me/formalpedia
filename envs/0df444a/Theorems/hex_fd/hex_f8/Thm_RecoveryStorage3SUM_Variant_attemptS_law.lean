-- Prove2me | Theorems.hex_fd.hex_f8.Thm_RecoveryStorage3SUM_Variant_attemptS_law
-- name    : RecoveryStorage3SUM.Variant.attemptS_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:41.119445+00:00
-- url     : https://prove2.me/theorems/fdf81b09-43e7-49db-bdbe-81ff233c7075
-- title:
--   One attempt is uniform
-- statement:
--   An attempt draws a uniform prime of $[R_p,2R_p)$ (as a uniform index into the sorted list of these primes) followed by $K$ independent partitions produced by the shuffle-and-cut sampler. If the prime range is nonempty, the attempt is uniformly distributed over the product of the primes of $[R_p,2R_p)$ and the $K$-tuples of balanced partitions of $A$ into $L$ parts.
--
--   This is the law of one execution of line 5 of Algorithm 1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1 line 5, p.7

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[pure, Sampler]** One attempt is uniform on `attemptSpaceP` (uses `partS_law`). -/
theorem attemptS_law (as : List ℤ) (has : as.Nodup) (Rp K L : ℕ) (hL : 0 < L)
    (hRp : (primeSpaceP Rp).Nonempty) (g : ℕ × (Fin K → as.toFinset → Fin L) → ℝ) :
    (attemptS as Rp K L hL).expect g = unifAvg (attemptSpaceP as.toFinset Rp K L) g := by sorry

end RecoveryStorage3SUM.Variant
