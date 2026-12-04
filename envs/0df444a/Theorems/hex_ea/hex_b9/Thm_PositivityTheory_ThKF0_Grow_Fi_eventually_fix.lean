-- Prove2me | Theorems.hex_ea.hex_b9.Thm_PositivityTheory_ThKF0_Grow_Fi_eventually_fix
-- name    : PositivityTheory.ThKF0.Grow.Fi.eventually_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:56:00.47804+00:00
-- url     : https://prove2.me/theorems/eab9bca4-13c8-5562-8aae-4dabd46e9b83
-- title:
--   Fi: eventually fix
-- statement:
--   The Fi construction uses the eventually fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowFin.lean#L32-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowFin.lean#L32-L63

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_03.hex_45.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Fi
open scoped Matrix NNReal ENNReal Classical Pointwise
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF0.Grow.Fi.eventually_fix (c : Af F → ℂ) (hc : IsLocallyConstant c) (h0 : c 0 = 1) (e : Af F) {g : (κ → Af F) → ℂ}
    (hg : g ∈ SB (κ → Af F)) : ∀ᶠ w in 𝓝 (0 : (κ → Af F) × (κ → Af F)), ∀ x,
      c (x ⬝ᵥ w.2 + e * (w.1 ⬝ᵥ w.2)) * g (x + w.1) = g x := by sorry
