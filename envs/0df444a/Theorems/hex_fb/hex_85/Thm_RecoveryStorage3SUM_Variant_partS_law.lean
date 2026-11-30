-- Prove2me | Theorems.hex_fb.hex_85.Thm_RecoveryStorage3SUM_Variant_partS_law
-- name    : RecoveryStorage3SUM.Variant.partS_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:36.668492+00:00
-- url     : https://prove2.me/theorems/fb8567b4-935d-4e7a-b16d-32301cb2dd86
-- title:
--   Shuffling and cutting gives a uniform balanced partition
-- statement:
--   Let $A$ be a list of $n$ distinct integers and $L\ge1$. Shuffle $A$ uniformly (Fisher–Yates), assign the element in position $t$ to class $t\bmod L$, and label the classes by an independent uniform shuffle of $[L]$. The resulting map $\pi:A\to[L]$ is uniformly distributed over the balanced partitions, those whose parts all have size $\lfloor n/L\rfloor$ or $\lceil n/L\rceil$.
--
--   This realizes the random balanced partitions of line 5 of Algorithm 1 with coin draws.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1 line 5, p.7

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[pure, Sampler counting]** Shuffle `A`, cut it into the `L` residue classes of positions, and
label the classes by a shuffle of `[0, L)`: this is the uniform law on balanced partitions. -/
theorem partS_law (as : List ℤ) (has : as.Nodup) (L : ℕ) (hL : 0 < L)
    (g : (as.toFinset → Fin L) → ℝ) :
    (partS as L hL).expect g = unifAvg (balancedSpace as.toFinset L) g := by sorry

end RecoveryStorage3SUM.Variant
