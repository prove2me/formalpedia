-- Prove2me | Theorems.hex_e6.hex_f7.Thm_BN_mem_chiVec3Param_of_add_vecMulVec
-- name    : BN.mem_chiVec3Param_of_add_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:32.483395+00:00
-- url     : https://prove2.me/theorems/e6f7b236-a781-5633-aace-6c24bdca8b35
-- title:
--   BN: mem chi Vec3 Param of add vec Mul Vec
-- statement:
--   The BN construction uses the mem chi Vec3 Param of add vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L262-L285
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L262-L285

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

theorem BN.mem_chiVec3Param_of_add_vecMulVec {X : Matrix V V ℝ} {u v : V → ℝ}
    (hX : X = vecMulVec u u + vecMulVec v v)
    (hnorm : inner (offEdgeMatrix G) (X ⊙ X) = 1)
    (hnn : ∀ i j, G.Adj i j → 0 ≤ X i j) :
    (u, v) ∈ chiVec3Param G := by sorry
