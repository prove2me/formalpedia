-- Prove2me | Theorems.hex_e2.hex_85.Thm_QEC_Distillation_HH18Parameterized_routedDepthTypedSuccessfulOutputCost_le_six_fifths
-- name    : QEC.Distillation.HH18Parameterized.routedDepthTypedSuccessfulOutputCost_le_six_fifths
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T20:07:03.648206+00:00
-- url     : https://prove2.me/theorems/e28510d6-7521-4c49-b683-e0ca4ef514c7
-- title:
--   HH18 Parameterized: routed Depth Typed Successful Output Cost le six fifths
-- statement:
--   The uniformly positive pooled yield gives a constant-factor bound on the
--   typed routed input-per-successful-output cost.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/PathYield.lean#L419-L439
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/PathYield.lean#L419-L439

import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_4b.hex_52.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_PathEnvelope
import Definitions.hex_ea.hex_12.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_PathYield
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
attribute [local instance 100] Fintype.ofFinite

theorem QEC.Distillation.HH18Parameterized.routedDepthTypedSuccessfulOutputCost_le_six_fifths {w r m : Nat}
    (h : Admissible w r m) (hdegree : 3 * r < m)
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : routedDepthInitialSmallDomain w r m epsilon)
    (depth : Nat) :
    routedDepthTypedSuccessfulOutputCost h hdegree epsilon hsmall depth ≤
      (6 / 5 : ℝ) * ((physicalInputCount m w : ℝ) / logicalOutputCount m w) ^ depth := by sorry
