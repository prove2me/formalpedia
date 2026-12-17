-- Prove2me | Theorems.hex_de.hex_f1.Thm_Young_Hybrid_LSeries_eq_c0_add
-- name    : Young.Hybrid.LSeries_eq_c0_add
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:51.091092+00:00
-- url     : https://prove2.me/theorems/def11329-aa82-5af4-9b9e-68633f94fa0b
-- title:
--   The second summation by parts
-- statement:
--   **The second summation by parts**: if $f$ and $T$ are bounded and $Re s > 1$, then $Σ f(n) n^{-s} = c_0 + Σ T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunGrowth`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunGrowth.lean#L140-L192

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

theorem Young.Hybrid.LSeries_eq_c0_add {N : ℕ} {Mf MT : ℝ} (hf : ∀ n, ‖f n‖ ≤ Mf)
    (hT : ∀ n, ‖pT f N n‖ ≤ MT) {s : ℂ} (hs : 1 < s.re) :
    LSeries f s = pc0 f N + ∑' n, pT f N n * dd s n := by sorry
