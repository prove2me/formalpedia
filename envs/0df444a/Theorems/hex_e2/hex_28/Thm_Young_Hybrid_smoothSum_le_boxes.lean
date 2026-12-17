-- Prove2me | Theorems.hex_e2.hex_28.Thm_Young_Hybrid_smoothSum_le_boxes
-- name    : Young.Hybrid.smoothSum_le_boxes
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:11.364418+00:00
-- url     : https://prove2.me/theorems/e228a1ce-73b8-59e2-b856-7529a0a70f8f
-- title:
--   CauchySchwarz over dyadic boxes
-- statement:
--   **Cauchy–Schwarz over dyadic boxes.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInftyBox`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyBox.lean#L118-L131

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.smoothSum_le_boxes (w : YWeight) {Q T N : ℝ} {k : ℕ} (hT : 0 < T) (α : ℕ × ℕ → ℂ) :
    smoothSum w Q k T N α ≤ ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ^ 2 *
      ∑ a ∈ range (Nat.log 2 ⌊N⌋₊ + 1), ∑ b ∈ range (Nat.log 2 ⌊N⌋₊ + 1),
        smoothSum w Q k T N (boxCut a b α) := by sorry
