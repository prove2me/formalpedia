-- Prove2me | Theorems.hex_f2.hex_75.Thm_PositivityTheory_ThKF0_LagAlg_exists_mats
-- name    : PositivityTheory.ThKF0.LagAlg.exists_mats
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:06.29449+00:00
-- url     : https://prove2.me/theorems/f2758c14-82e0-5b90-bdf3-c89feab421e2
-- title:
--   Lag Alg: exists mats
-- statement:
--   The Lag Alg construction uses the exists mats property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/LagAlg.lean#L12-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/LagAlg.lean#L12-L47

import Definitions.hex_96.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOne
import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.WeilM GlobalTheory.CompanionTheory.ThetaAvg
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.LagAlg
variable {F : Type} [Field F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF0.LagAlg.exists_mats (L : Submodule F ((κ → F) × (κ → F))) (hL : ∀ a, a ∈ L ↔ ∀ b ∈ L, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) :
    ∃ P b : Matrix κ κ F, P * P = P ∧ bᵀ = b ∧ (∀ x, (P *ᵥ x, (b * P) *ᵥ x) ∈ L) ∧
      ∀ y, ((0 : Matrix κ κ F) *ᵥ y, (1 - P)ᵀ *ᵥ y) ∈ L := by sorry
