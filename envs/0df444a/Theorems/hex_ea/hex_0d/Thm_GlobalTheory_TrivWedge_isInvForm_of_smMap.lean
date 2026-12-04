-- Prove2me | Theorems.hex_ea.hex_0d.Thm_GlobalTheory_TrivWedge_isInvForm_of_smMap
-- name    : GlobalTheory.TrivWedge.isInvForm_of_smMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:01:44.359656+00:00
-- url     : https://prove2.me/theorems/ea0d0c70-45ea-588a-bd88-0a4b8c822b64
-- title:
--   Triv Wedge: is Inv Form of sm Map
-- statement:
--   The Triv Wedge construction uses the is Inv Form of sm Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialWedgeDecompositionDiscreteSeriesLargeGaps.lean#L116-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialWedgeDecompositionDiscreteSeriesLargeGaps.lean#L116-L148

import Mathlib
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_f8.hex_32.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionParametersStatement
import Definitions.hex_99.hex_d8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesParameterUniqueStatement
import Definitions.hex_35.hex_f1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionInjectiveParameters
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_39.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialWedgeDecompositionDiscreteSeriesLargeGaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TrivWedge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem GlobalTheory.TrivWedge.isInvForm_of_smMap (hK : PI.KFinSmooth) {ε : Fin (2 * r + k + 1) → Bool} {m' : Fin (2 * r + k + 1) → ℝ}
    {R R' : Rep k r} (hR' : R'.IsDG ε m') {T : R.H → R'.H} (hT : SmMap R R' T)
    (hTg : ∀ g ∈ GG k r, ∀ y ∈ R.sm, T (R.σ g y) = R'.σ g (T y)) :
    IsInvForm R R' (fun y y' => ⟪y', T y⟫_ℂ) := by sorry
