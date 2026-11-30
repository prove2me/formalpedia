-- Prove2me | Theorems.hex_dd.hex_a8.Thm_GlobalTheory_AutomorphicL2Unitary_isRepOp_of_integrable
-- name    : GlobalTheory.AutomorphicL2Unitary.isRepOp_of_integrable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:14:19.048734+00:00
-- url     : https://prove2.me/theorems/dda82d6e-d53c-5be9-b6e2-ed59559424a9
-- title:
--   Automorphic L2 Unitary: is Rep Op of integrable
-- statement:
--   The Automorphic L2 Unitary construction uses the is Rep Op of integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AestronglyMeasurableQuotMeasureIffLift.lean#L151-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AestronglyMeasurableQuotMeasureIffLift.lean#L151-L153

import Mathlib
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_97.hex_4a.Thm_GlobalTheory_OpTrace_IsUnitaryRep_isRepOp_of_integrable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.AutomorphicL2Unitary
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {π : G →* (H →L[ℂ] H)} {W U : Submodule ℂ H}
variable [CompleteSpace H] [TopologicalSpace G]
variable [MeasurableSpace G] {μ : Measure G} {f : G → ℂ}
omit [CompleteSpace H]

theorem GlobalTheory.AutomorphicL2Unitary.isRepOp_of_integrable [SecondCountableTopology G] [OpensMeasurableSpace G] (hπ : IsUnitaryRep π)
    (hf : Integrable f μ) : IsRepOp π μ f (repOp π μ f) := by sorry
