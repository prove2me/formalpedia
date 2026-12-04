-- Prove2me | Theorems.hex_f7.hex_01.Thm_PositivityTheory_RgUd_Form_U_Lift2_lat_shrink
-- name    : PositivityTheory.RgUd.Form.U.Lift2.lat_shrink
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:53:26.929733+00:00
-- url     : https://prove2.me/theorems/f7016ac5-c846-5cfe-949f-ccd0302683a4
-- title:
--   Lift2: lat shrink
-- statement:
--   The Lift2 construction uses the lat shrink property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/MeasurableSpaceSecondLift.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/MeasurableSpaceSecondLift.lean#L52-L55

import Definitions.hex_a4.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_AvNonneg
import Definitions.hex_e7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedAbsDetMulIntegralCompMulVecFinitePlace
import Mathlib
import Definitions.hex_b6.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorOpenCompactStatement
import Definitions.hex_8d.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexAnnihilatorsDualityStatement
import Definitions.hex_ec.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeAnnihilatorWithinNhdsStatement
import Definitions.hex_fe.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenCompactLatticeContainingStatement
import Definitions.hex_11.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianDualMeasure_DualMeasure
import Definitions.hex_82.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianDualMeasure_SecondCountableTopologyAndT2Space
import Definitions.hex_19.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContinuousSectionVecMulOrbitStatement
import Definitions.hex_19.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyHaarDetEqOneNearOneStatement
import Definitions.hex_d6.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureSubgroupRelIndexMulStatement
import Definitions.hex_54.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGLLastBasisVecMulEqStatement
import Definitions.hex_9d.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteImageCompactOpenQuotient
import Definitions.hex_33.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_MeasurableSpaceSecondLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.SplitWeil GlobalTheory.BZMir Filter
open scoped Topology ENNReal NNReal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {n : ℕ}

theorem PositivityTheory.RgUd.Form.U.Lift2.lat_shrink (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {U : Set (Fin n → k)} (hU : U ∈ 𝓝 (0 : Fin n → k)) :
    ∃ A : AddSubgroup (Fin n → k), Lat A ∧ (perp ψ A : Set _) ⊆ U := by sorry
