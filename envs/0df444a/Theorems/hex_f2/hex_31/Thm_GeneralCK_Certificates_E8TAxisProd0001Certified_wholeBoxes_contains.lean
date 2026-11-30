-- Prove2me | Theorems.hex_f2.hex_31.Thm_GeneralCK_Certificates_E8TAxisProd0001Certified_wholeBoxes_contains
-- name    : GeneralCK.Certificates.E8TAxisProd0001Certified.wholeBoxes_contains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T04:03:54.314749+00:00
-- url     : https://prove2.me/theorems/f231c3ca-0f91-437e-9d8f-df9bfe6df7ca
-- title:
--   Canonical inverse jets throughout E8 production cell 0001
-- statement:
--   For every real point in the exact rectangle of production cell 0001, the four stored whole-cell boxes contain the canonical E8 inverse jets at its four required slopes.
-- source:
--   https://github.com/dpwoodru/general-courtade-kumar-lean/releases/tag/v1.0

import Definitions.hex_eb.hex_20.Def_GeneralCK_E8_Prod0001_graph_mixed_data
import Definitions.hex_9c.hex_67.Def_GeneralCK_E8_Prod0001_inputs
import Definitions.hex_ba.hex_4a.Def_GeneralCK_E8_Prod0001_leaf_data
import Definitions.hex_68.hex_60.Def_GeneralCK_E8_canonical_inverse_jet
import Definitions.hex_32.hex_5c.Def_GeneralCK_E8_first_cell_Taylor_interface
import Definitions.hex_8e.hex_f4.Def_GeneralCK_E8_first_cell_inputs
import Definitions.hex_98.hex_30.Def_GeneralCK_E8_first_cell_jet_graphs
import Definitions.hex_d4.hex_4d.Def_GeneralCK_E8_interval_checkers
import Definitions.hex_54.hex_4e.Def_GeneralCK_E8_mixed_polynomial_interface
import Definitions.hex_a3.hex_8a.Def_GeneralCK_E8_reusable_cell_interface
import Definitions.hex_7f.hex_4f.Def_GeneralCK_E8_semantic_core
import Definitions.hex_a0.hex_bb.Def_GeneralCK_MixedBounds
import Definitions.hex_6d.hex_a6.Def_GeneralCK_RB2_checker_semantics_v2
import Definitions.hex_81.hex_60.Def_GeneralCK_RB2_program_data
import Definitions.hex_dc.hex_99.Def_GeneralCK_bellman
import Definitions.hex_16.hex_1d.Def_GeneralCK_correction_entries
import Definitions.hex_ad.hex_9f.Def_GeneralCK_statement
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

open GeneralCK GeneralCK.Certificates GeneralCK.Certificates.E8TAxisProd0001Certified
open GeneralCK Set E8TAxisDeltaDirectionalJet E8TAxisMixedCoefficients
open E8TAxisGeneralCenteredTaylor E8TAxisPartitionKernel
open E8TAxisProd0001Geometry E8TAxisProd0001CertifiedArithmetic

theorem GeneralCK.Certificates.E8TAxisProd0001Certified.wholeBoxes_contains {s t : ℝ} (h : InCell s t) : wholeBoxes.ContainsAt s t := by sorry
