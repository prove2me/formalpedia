-- Prove2me | Theorems.hex_e6.hex_27.Thm_SquareMaximality_Dual_exp_squareLatticeEntropy_le_of_scan_bounds
-- name    : SquareMaximality.Dual.exp_squareLatticeEntropy_le_of_scan_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:13:48.303826+00:00
-- url     : https://prove2.me/theorems/e6279e79-f7d4-5d97-9b0b-09680897318d
-- title:
--   Dual: exp square Lattice Entropy le of scan bounds
-- statement:
--   The entropy-product contradiction: a density-one family of scan
--   multipliers bounded by `M`, with a fixed bound `4` on all remaining prefix
--   multipliers, forces the lattice entropy multiplier itself to be at most `M`.
--   Matrix--Tree is the only graph-theoretic input.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulk.lean#L312-L363
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulk.lean#L312-L363

import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Filter
open scoped Topology BigOperators
noncomputable section

theorem SquareMaximality.Dual.exp_squareLatticeEntropy_le_of_scan_bounds
    (hMatrixTree : RectangleCofactorInput)
    (z : Boundary.LatticePoint) {X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) {M : ℝ}
    (hfour : SquarePrefixMultiplierUpperBound 4)
    (hscan : SquareScanMultiplierUpperBound z X Y hx hy M) :
    Real.exp squareLatticeEntropy ≤ M := by sorry
