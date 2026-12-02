-- Prove2me | Theorems.hex_ee.hex_e9.Thm_HansenPedersen_ConvexityCharacterization_star_defect_intertwine
-- name    : HansenPedersen.ConvexityCharacterization.star_defect_intertwine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:58:49.564306+00:00
-- url     : https://prove2.me/theorems/eee9f008-1dbb-489b-82e9-d5a90ac17095
-- title:
--   Convexity Characterization: star defect intertwine
-- statement:
--   Star-adjoint form of `defect_intertwine`, moving the intertwining identity
--   to `C*`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/DefectOperators.lean#L207-L220
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/DefectOperators.lean#L207-L220

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
set_option autoImplicit true
open HansenPedersen
universe u v
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
open scoped ComplexOrder

theorem HansenPedersen.ConvexityCharacterization.star_defect_intertwine {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    {C : L K} (hC : ‖C‖ ≤ 1) :
    star C * defectLeft C = defectRight C * star C := by sorry
