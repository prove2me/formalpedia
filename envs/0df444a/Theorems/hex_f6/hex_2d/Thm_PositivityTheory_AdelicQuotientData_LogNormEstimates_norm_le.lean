-- Prove2me | Theorems.hex_f6.hex_2d.Thm_PositivityTheory_AdelicQuotientData_LogNormEstimates_norm_le
-- name    : PositivityTheory.AdelicQuotientData.LogNormEstimates.norm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:58:52.756727+00:00
-- url     : https://prove2.me/theorems/f62d0c9f-371c-548f-98d5-20ae168bc4ef
-- title:
--   Log Norm Estimates: norm le
-- statement:
--   The Log Norm Estimates construction uses the norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LogNormEstimates.lean#L25-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LogNormEstimates.lean#L25-L39

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_80.hex_fe.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LogNormEstimates
import Theorems.hex_a0.hex_57.Thm_GlobalTheory_Doubling_IsIwasawa_norm_le
import Theorems.hex_da.hex_bb.Thm_GlobalTheory_LFun_Bounded_norm_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.LogNormEstimates

theorem PositivityTheory.AdelicQuotientData.LogNormEstimates.norm_le {p : ℂ} {D a b : ℝ} (hD : 0 < D) (ha : 0 < a) (h : p ≠ 0 → a ≤ D ∧ D ≤ b) (z z₀ : ℂ) :
    ‖p * (D : ℂ) ^ z‖ ≤ ‖p * (D : ℂ) ^ z₀‖ * Real.exp ((|Real.log a| + |Real.log b|) * |z.re - z₀.re|) := by sorry
