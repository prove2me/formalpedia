-- Prove2me | Theorems.hex_f8.hex_69.Thm_Auto_aux_rv_unitIntervalKernel_integrable
-- name    : Auto.aux_rv_unitIntervalKernel_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:24.285997+00:00
-- url     : https://prove2.me/theorems/f869181b-5f08-5b6f-a018-38efc56ba4a2
-- title:
--   Auto: aux rv unit Interval Kernel integrable
-- statement:
--   The Auto construction uses the aux rv unit Interval Kernel integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4397-L4400
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4397-L4400

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_rv_unitIntervalKernel_integrable : Integrable unitIntervalKernel volume := by sorry
