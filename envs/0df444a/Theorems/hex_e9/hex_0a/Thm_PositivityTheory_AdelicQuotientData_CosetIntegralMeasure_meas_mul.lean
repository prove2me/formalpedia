-- Prove2me | Theorems.hex_e9.hex_0a.Thm_PositivityTheory_AdelicQuotientData_CosetIntegralMeasure_meas_mul
-- name    : PositivityTheory.AdelicQuotientData.CosetIntegralMeasure.meas_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:09:10.493327+00:00
-- url     : https://prove2.me/theorems/e90ad88d-b450-540f-8c03-fb1677c2b433
-- title:
--   Coset Integral Measure: meas mul
-- statement:
--   The Coset Integral Measure construction uses the meas mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CosetIntegralMeasure.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CosetIntegralMeasure.lean#L18-L19

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_d1.hex_1f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CosetIntegralMeasure
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open PositivityTheory.AdelicQuotientData.CosetIntegralMeasure
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.CosetIntegralMeasure.meas_mul (g : GA E k) : Measurable (fun h : GA E k => g * h) := by sorry
