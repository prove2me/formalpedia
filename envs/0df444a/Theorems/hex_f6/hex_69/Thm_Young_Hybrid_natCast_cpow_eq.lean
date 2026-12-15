-- Prove2me | Theorems.hex_f6.hex_69.Thm_Young_Hybrid_natCast_cpow_eq
-- name    : Young.Hybrid.natCast_cpow_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:01.243345+00:00
-- url     : https://prove2.me/theorems/f669cfd9-2799-5fe5-a31c-21fa6961813a
-- title:
--   n^{it} as an exponential
-- statement:
--   For an integer $n\ge1$ and real $t$, $$n^{it}=\exp(i\,t\log n).$$
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `HybridSieve`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean#L263-L267

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}
open Complex

theorem Young.Hybrid.natCast_cpow_eq {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ ((t : ℂ) * I) = cexp ((t * Real.log n : ℝ) * I) := by sorry
