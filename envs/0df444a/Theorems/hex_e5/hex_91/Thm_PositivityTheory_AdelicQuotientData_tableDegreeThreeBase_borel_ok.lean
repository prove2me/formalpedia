-- Prove2me | Theorems.hex_e5.hex_91.Thm_PositivityTheory_AdelicQuotientData_tableDegreeThreeBase_borel_ok
-- name    : PositivityTheory.AdelicQuotientData.tableDegreeThreeBase.borel_ok
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:14.671393+00:00
-- url     : https://prove2.me/theorems/e591422b-3e10-5202-ab85-4197b907574e
-- title:
--   table Degree Three Base: borel ok
-- statement:
--   The table Degree Three Base construction uses the borel ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TableDegreeThreeBase.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TableDegreeThreeBase.lean#L26-L26

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZero
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageTranslateInvariantStatement
import Definitions.hex_63.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAddOfPeriodicStatement
import Definitions.hex_73.hex_70.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TableDegreeThreeBase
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
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.tableDegreeThreeBase
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι]

theorem PositivityTheory.AdelicQuotientData.tableDegreeThreeBase.borel_ok : BorelSpace (ι → Ad E) := by sorry
