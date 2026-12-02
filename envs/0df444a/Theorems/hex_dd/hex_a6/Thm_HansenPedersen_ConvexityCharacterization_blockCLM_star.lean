-- Prove2me | Theorems.hex_dd.hex_a6.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_star
-- name    : HansenPedersen.ConvexityCharacterization.blockCLM_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:57:42.097195+00:00
-- url     : https://prove2.me/theorems/dda637f5-819a-5849-83f4-e1798977b451
-- title:
--   Convexity Characterization: block CLM star
-- statement:
--   Adjoint of a concrete two-by-two block operator is the conjugate-transpose
--   block operator.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L125-L136
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L125-L136

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
variable {K : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem HansenPedersen.ConvexityCharacterization.blockCLM_star (a b c d : L K) :
    star (blockCLM a b c d) = blockCLM (star a) (star c) (star b) (star d) := by sorry
