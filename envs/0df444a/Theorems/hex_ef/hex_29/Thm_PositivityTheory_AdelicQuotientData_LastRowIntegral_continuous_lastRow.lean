-- Prove2me | Theorems.hex_ef.hex_29.Thm_PositivityTheory_AdelicQuotientData_LastRowIntegral_continuous_lastRow
-- name    : PositivityTheory.AdelicQuotientData.LastRowIntegral.continuous_lastRow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:46.431383+00:00
-- url     : https://prove2.me/theorems/ef29847d-b70e-508a-8a7b-fdc614b4f600
-- title:
--   Last Row Integral: continuous last Row
-- statement:
--   The Last Row Integral construction uses the continuous last Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LastRowIntegral.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LastRowIntegral.lean#L50-L54

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_a3.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LastRowIntegral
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
open PositivityTheory.AdelicQuotientData.LastRowIntegral
open ValuativeRel
variable {E : Type} [Field E] [NumberField E]

theorem PositivityTheory.AdelicQuotientData.LastRowIntegral.continuous_lastRow {k : ℕ} : Continuous (lastRow : GA E k → Fin k → Ad E) := by sorry
