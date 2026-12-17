-- Prove2me | Theorems.hex_f5.hex_2f.Thm_Young_Hybrid_integral_env_le
-- name    : Young.Hybrid.integral_env_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:03.081228+00:00
-- url     : https://prove2.me/theorems/f52fe779-e2c1-5b5a-b009-c4def45feaae
-- title:
--   Averaging against the envelope
-- statement:
--   **Averaging against the envelope**: if $G \ge  0$ is continuous and $\int _a^{a+s} G \le  D$ for all $a$, then $G (1 + |t|/s)^{-2}$ is integrable with integral $\le  4D$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Averaging`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Averaging.lean#L79-L115

import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Mathlib

open Finset MeasureTheory Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.integral_env_le {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t) {s D : ℝ}
    (hs : 0 < s) (hblock : ∀ a, ∫ t in a..a + s, G t ≤ D) :
    Integrable (fun t ↦ G t * envW s t) ∧ ∫ t, G t * envW s t ≤ 4 * D := by sorry
