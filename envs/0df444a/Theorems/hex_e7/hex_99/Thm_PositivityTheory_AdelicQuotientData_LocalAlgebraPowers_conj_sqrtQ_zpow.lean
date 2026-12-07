-- Prove2me | Theorems.hex_e7.hex_99.Thm_PositivityTheory_AdelicQuotientData_LocalAlgebraPowers_conj_sqrtQ_zpow
-- name    : PositivityTheory.AdelicQuotientData.LocalAlgebraPowers.conj_sqrtQ_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:34:03.570829+00:00
-- url     : https://prove2.me/theorems/e79927ab-58e2-5425-8308-cc50376dcc3e
-- title:
--   Local Algebra Powers: conj sqrt Q zpow
-- statement:
--   The Local Algebra Powers construction uses the conj sqrt Q zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LocalAlgebraPowers.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LocalAlgebraPowers.lean#L84-L88

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
import Definitions.hex_86.hex_63.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LocalAlgebraPowers
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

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
open PositivityTheory.AdelicQuotientData.LocalAlgebraPowers
variable {E : Type} [Field E] [NumberField E] {S : Finset (Pl E)}

theorem PositivityTheory.AdelicQuotientData.LocalAlgebraPowers.conj_sqrtQ_zpow (w : Off E S) (j : ℤ) :
    conj (sqrtQ (w.1.adicCompletion E) ^ j) = sqrtQ (w.1.adicCompletion E) ^ j := by sorry
