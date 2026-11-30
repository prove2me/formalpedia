-- Prove2me | Theorems.hex_e7.hex_22.Thm_BN_exists_add_vecMulVec_of_posSemidef_rank_le_two
-- name    : BN.exists_add_vecMulVec_of_posSemidef_rank_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:12:15.862101+00:00
-- url     : https://prove2.me/theorems/e7223d64-478e-5522-835b-ccf6e09890b7
-- title:
--   BN: exists add vec Mul Vec of pos Semidef rank le two
-- statement:
--   A real PSD matrix of rank at most two is a sum of two real outer products.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L121-L160
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L121-L160

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem BN.exists_add_vecMulVec_of_posSemidef_rank_le_two
    {X : Matrix V V ℝ} (hX : X.PosSemidef) (hr : X.rank ≤ 2) :
    ∃ u v : V → ℝ, X = vecMulVec u u + vecMulVec v v := by sorry
