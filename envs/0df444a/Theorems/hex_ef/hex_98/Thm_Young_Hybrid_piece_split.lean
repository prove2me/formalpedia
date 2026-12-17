-- Prove2me | Theorems.hex_ef.hex_98.Thm_Young_Hybrid_piece_split
-- name    : Young.Hybrid.piece_split
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:04.368081+00:00
-- url     : https://prove2.me/theorems/ef989757-da6d-5f95-8aff-9e067383cda3
-- title:
--   The truncated split of one Mobius piece
-- statement:
--   **The truncated split of one Möbius piece.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairSplit.lean#L272-L295

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.piece_split {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    (χ : DirichletCharacter ℂ M) (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) {Y Ys : ℝ} (hY : Ys ≤ Y) :
    ∑' c : CopPair, pairCoef χ u c.1 * dualW q M χs u N (-ε) (xc c) =
      ∑ c ∈ copLe Y, pairCoef χ u c.1 * polar0 M χs u N (xc c) -
        ∑ c ∈ copLe Y \ copLe Ys, pairCoef χ u c.1 * polar0 M χs u N (xc c) +
        ∑ c ∈ copLe Ys, pairCoef χ u c.1 * dualW q M χs u N (1 - ε) (xc c) +
        ∑' c : CopPair, (if c ∈ copLe Ys then 0 else
          pairCoef χ u c.1 * dualW q M χs u N (-ε) (xc c)) := by sorry
