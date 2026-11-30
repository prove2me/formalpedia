-- Prove2me | Theorems.hex_e3.hex_e2.Thm_syracuse_descent_new23_step13_chunk02_seven_mod32
-- name    : syracuse_descent_new23_step13_chunk02_seven_mod32
-- status  : Proved
-- author  : @Sneed
-- created : 2026-10-01T08:02:37.643883+00:00
-- url     : https://prove2.me/theorems/e3e29711-dafb-468a-8199-980b855e5e47
-- title:
--   Syracuse step-13 descent on chunk 2/2 at $2^{23}$
-- statement:
--   For any natural number whose residue modulo $2^{23}$ belongs to the named 785-element chunk, the accelerated Syracuse iterate $T^{13}(n)$ is strictly smaller than $n$. Every representative in this chunk has total stripped exponent $S=22$, with $S+1\le 23$ and $3^{13}<2^{22}$, so the fixed representative certificate transfers to the full residue class.
-- source:
--   Computational certificate child of the Prove2Me Collatz residual tree; uniformity theorem https://prove2.me/theorems/cd79de19-4613-42b0-afc9-48de75023e4a.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_39.hex_85.Def_syracuseSevenMod32New23Step13Chunk02Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_new23_step13_chunk02_seven_mod32 (n : ℕ)
    (h : n % 8388608 ∈ syracuseSevenMod32New23Step13Chunk02Classes) :
    syracuseStep^[13] n < n := by sorry
