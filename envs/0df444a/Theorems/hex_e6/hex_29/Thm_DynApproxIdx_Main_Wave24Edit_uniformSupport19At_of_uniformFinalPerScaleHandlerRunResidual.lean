-- Prove2me | Theorems.hex_e6.hex_29.Thm_DynApproxIdx_Main_Wave24Edit_uniformSupport19At_of_uniformFinalPerScaleHandlerRunResidual
-- name    : DynApproxIdx.Main.Wave24Edit.uniformSupport19At_of_uniformFinalPerScaleHandlerRunResidual
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T15:50:34.828885+00:00
-- url     : https://prove2.me/theorems/e629e446-adcf-5f15-84e1-9634de577553
-- title:
--   Closing reduction of Theorem 1.1 at the repaired E19 layer (exponent four, $K=\max(C_0,10^{24})$)
-- statement:
--   The two run contracts of the fixed-scale word-RAM machine — the edit branch and the residual-query branch, sharing one program pair, one parse schedule per workload and one persistent image, at clock exponent four and counting constant $K=\max(C_0,10^{24})$ — imply the uniform support interface of Theorem 1.1, at the repaired E19 layer whose body certificate charges the directory walk's step limit to the clock budget instead of to a cell allowance. The residual at this layer is definitionally the E18 residual, so the accepted exponent-four reduction applies unchanged; this is a reduction and does not discharge the residual.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Theorem 1.1 p. 2 (PDF 4), Sections 3.2 and 8-9, Appendix B; field shapes from the machine-checked budget audits of waves 21-24.

import Definitions.hex_e0.hex_b5.Def_DynApproxIdx_Main_D02Assembly19At

namespace DynApproxIdx.Main.Wave24Edit

open DynBrooks FixedScaleInterface Wave16Edit Wave17Counting

/-- The closing reduction at the repaired E19 layer: the residual of the two native run
contracts implies the uniform support interface of Theorem 1.1. -/
theorem uniformSupport19At_of_uniformFinalPerScaleHandlerRunResidual
    (h : UniformFinalPerScaleHandlerRunResidual19At) :
    NativeFixedScaleHandlers.UniformSupport := by sorry

end DynApproxIdx.Main.Wave24Edit
