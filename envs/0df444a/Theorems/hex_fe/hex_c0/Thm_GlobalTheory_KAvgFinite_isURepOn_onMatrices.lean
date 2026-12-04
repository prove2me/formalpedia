-- Prove2me | Theorems.hex_fe.hex_c0.Thm_GlobalTheory_KAvgFinite_isURepOn_onMatrices
-- name    : GlobalTheory.KAvgFinite.isURepOn_onMatrices
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:05:25.982359+00:00
-- url     : https://prove2.me/theorems/fec0491f-1dc2-5142-b1a9-095f5337c514
-- title:
--   KAvg Finite: is URep On on Matrices
-- statement:
--   The KAvg Finite construction uses the is URep On on Matrices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsKProjectorFiniteDim.lean#L207-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsKProjectorFiniteDim.lean#L207-L212

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientExistence
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixConclIffOfIsDS
import Definitions.hex_fa.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFinite
import Definitions.hex_ae.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentity
import Definitions.hex_9f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteApproximateIdentity
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_df.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKProjectorFiniteDim
import Theorems.hex_82.hex_3f.Thm_GlobalTheory_SchurProjCompare_isURepOn_iff
import Theorems.hex_62.hex_f7.Thm_GlobalTheory_SchurProjCompare_onMatrices_umat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.KAvgFinite
open GlobalTheory.SchurProjCompare (onMatrices onMatrices_umat isURepOn_iff)
variable {n : ℕ} {ε : Fin n → Bool} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

theorem GlobalTheory.KAvgFinite.isURepOn_onMatrices {π : UJ ε →* (U →L[ℂ] U)} (hπ : IsUnitaryRep π) :
    IsURepOn (UJset ε) (onMatrices ⇑π) := by sorry
