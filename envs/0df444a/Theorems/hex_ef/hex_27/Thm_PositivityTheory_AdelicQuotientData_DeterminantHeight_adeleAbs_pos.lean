-- Prove2me | Theorems.hex_ef.hex_27.Thm_PositivityTheory_AdelicQuotientData_DeterminantHeight_adeleAbs_pos
-- name    : PositivityTheory.AdelicQuotientData.DeterminantHeight.adeleAbs_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:26.796404+00:00
-- url     : https://prove2.me/theorems/ef272fca-378c-55c3-9670-aa6d0b19e300
-- title:
--   Determinant Height: adele Abs pos
-- statement:
--   The Determinant Height construction uses the adele Abs pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/DeterminantHeight.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/DeterminantHeight.lean#L30-L33

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_66.hex_73.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_DeterminantHeight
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
open PositivityTheory.AdelicQuotientData.DeterminantHeight
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.DeterminantHeight.adeleAbs_pos {b : GA E k} (hb : b ∈ adelicBorel) (i : Fin k) :
    0 < adeleAbs ((b : Matrix (Fin k) (Fin k) (Ad E)) i i) := by sorry
