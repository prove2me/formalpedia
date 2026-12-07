-- Prove2me | Theorems.hex_f9.hex_79.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_mem_int_iff
-- name    : PositivityTheory.AdelicQuotientData.ExponentialDecomposition.mem_int_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:23:45.912712+00:00
-- url     : https://prove2.me/theorems/f9796934-5124-56d6-bca4-df84f30546ec
-- title:
--   Exponential Decomposition: mem int iff
-- statement:
--   The Exponential Decomposition construction uses the mem int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/ExponentialDecomposition.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/ExponentialDecomposition.lean#L57-L62

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_27.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ExponentialDecomposition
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
open PositivityTheory.AdelicQuotientData.ExponentialDecomposition
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.ExponentialDecomposition.mem_int_iff (w : Pl E) (x : w.adicCompletion E) :
    x ∈ (ValuativeRel.valuation (w.adicCompletion E)).integer ↔ x ∈ w.adicCompletionIntegers E := by sorry
