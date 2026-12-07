-- Prove2me | Theorems.hex_e1.hex_32.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_blk_iff
-- name    : PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.blk_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:28:49.648075+00:00
-- url     : https://prove2.me/theorems/e13250b7-202f-542f-93c8-db8617b9987f
-- title:
--   Unipotent Measure Properties: blk iff
-- statement:
--   The Unipotent Measure Properties construction uses the blk iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentMeasureProperties.lean#L61-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentMeasureProperties.lean#L61-L61

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_49.hex_9b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentMeasureProperties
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
open PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
variable {R : Type} [CommRing R] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.blk_iff {j : ℕ} {γ : GL (Fin k) R} : GlobalTheory j γ ↔ Fx (fun i => j ≤ (i : ℕ)) (fun c => j ≤ (c : ℕ)) γ := by sorry
