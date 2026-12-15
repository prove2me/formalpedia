-- Prove2me | Theorems.hex_e1.hex_9c.Thm_Young_Hybrid_youngSum_le_all
-- name    : Young.Hybrid.youngSum_le_all
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:09.145647+00:00
-- url     : https://prove2.me/theorems/e19c8729-b6df-58c7-a9f8-38a858873b1a
-- title:
--   Delta_Theta is at most Delta
-- statement:
--   $\Delta _\Theta  \le  \Delta $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Trivial`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean#L446-L467

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}
open scoped Classical

theorem Young.Hybrid.youngSum_le_all (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) :
    youngSum Θ Q k T N α ≤ youngSumAll Q k T N α := by sorry
