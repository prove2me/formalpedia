-- Prove2me | Theorems.hex_dc.hex_7d.Thm_PositivityTheory_AdelicQuotientData_PKLt1_law_superdiag
-- name    : PositivityTheory.AdelicQuotientData.PKLt1.law_superdiag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:28:10.109365+00:00
-- url     : https://prove2.me/theorems/dc7d24dd-3469-5806-ae2a-95fb258c1ed1
-- title:
--   PKLt1: law superdiag
-- statement:
--   The PKLt1 construction uses the law superdiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L123-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L123-L161

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a9.hex_5e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentZeroOfLevel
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
open PositivityTheory.AdelicQuotientData.PKLt1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m k : ℕ}
omit [IsTotallyComplex E]

theorem PositivityTheory.AdelicQuotientData.PKLt1.law_superdiag {F : Type} [Field F] (A : Matrix (Fin k) (Fin k) F) (hkm : k ≤ m) :
    Whittaker.superdiagSum (embM m A) = Whittaker.superdiagSum A := by sorry
