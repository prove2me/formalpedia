-- Prove2me | Theorems.hex_db.hex_69.Thm_UpperTheory_Reformulated_B_PreservedCoefficient_pres_new_coeff
-- name    : UpperTheory.Reformulated.B.PreservedCoefficient.pres_new_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:32.813363+00:00
-- url     : https://prove2.me/theorems/db69e800-113f-4310-bb3e-644deb3d9cbb
-- title:
--   Preserved Coefficient: pres new coeff
-- statement:
--   The Preserved Coefficient construction uses the pres new coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PreservedCoefficient.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PreservedCoefficient.lean#L17-L45

import Mathlib
import Definitions.hex_0a.hex_b2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PreservedCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.PreservedCoefficient.pres_new_coeff :
    ∀ {O σ : Type} [inst : CommRing O] [inst_1 : IsLocalRing O]
    (N : ℕ),
    ∀ h ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ O) ^ N,
      ∀ (a : σ →₀ ℕ),
        (MvPowerSeries.coeff a : MvPowerSeries σ O → O) h ∈
          IsLocalRing.maximalIdeal O ^ (N - (Finsupp.degree : (σ →₀ ℕ) → ℕ) a) := by sorry
