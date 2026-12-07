-- Prove2me | Theorems.hex_ea.hex_d6.Thm_PositivityTheory_AdelicQuotientData_TorusPowerExponential_A_closed
-- name    : PositivityTheory.AdelicQuotientData.TorusPowerExponential.A_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:08.939706+00:00
-- url     : https://prove2.me/theorems/ead655ed-338b-5f3d-ba27-f157ea470bdf
-- title:
--   Torus Power Exponential: A closed
-- statement:
--   The Torus Power Exponential construction uses the A closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TorusPowerExponential.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TorusPowerExponential.lean#L79-L85

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_c9.hex_a3.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TorusPowerExponential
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
open PositivityTheory.AdelicQuotientData.TorusPowerExponential
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.TorusPowerExponential.A_closed (S : Finset (Pl E))
    (hcl : ∀ (w : Pl E) (l : Fin k → ℤ), IsClopen {g : GA E k | Iwasawa.iwasawaExponent _ k (cLoc w g) = l})
    (l : Off E S →₀ (Fin k → ℤ)) : IsClosed (A S l) := by sorry
