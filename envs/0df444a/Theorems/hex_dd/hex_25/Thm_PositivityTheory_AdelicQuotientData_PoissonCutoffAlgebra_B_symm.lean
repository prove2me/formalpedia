-- Prove2me | Theorems.hex_dd.hex_25.Thm_PositivityTheory_AdelicQuotientData_PoissonCutoffAlgebra_B_symm
-- name    : PositivityTheory.AdelicQuotientData.PoissonCutoffAlgebra.B_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:48.685134+00:00
-- url     : https://prove2.me/theorems/dd25fc28-5c60-56fc-a2f2-c6937ab8ffbd
-- title:
--   Poisson Cutoff Algebra: B symm
-- statement:
--   The Poisson Cutoff Algebra construction uses the B symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PoissonCutoffAlgebra.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PoissonCutoffAlgebra.lean#L46-L47

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_80.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualOfCovolumeOne
import Definitions.hex_73.hex_5a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PoissonCutoffAlgebra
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
open PositivityTheory.AdelicQuotientData.PoissonCutoffAlgebra
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.PoissonCutoffAlgebra.B_symm (ψ : AddChar (Ad E) ℂ) (x y : Fin k → Ad E) : B ψ x y = B ψ y x := by sorry
