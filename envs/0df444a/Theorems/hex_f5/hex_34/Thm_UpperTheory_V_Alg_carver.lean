-- Prove2me | Theorems.hex_f5.hex_34.Thm_UpperTheory_V_Alg_carver
-- name    : UpperTheory.V.Alg.carver
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:42.027695+00:00
-- url     : https://prove2.me/theorems/f534b146-0ab2-41e1-85dc-95e19b2e9616
-- title:
--   Alg: carver
-- statement:
--   The Alg construction uses the carver property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/Carver.lean#L135-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/Carver.lean#L135-L178

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_a9.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Carver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.carver :
    ∀ (σ : Type) [Finite σ] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (wt : σ → X) (K : Type) [NormedField K] [IsAlgClosed K] (z : σ → K), (∃ p : K, p ≠ 0 ∧ ‖p‖ ≠ 1) →
      (∀ n : σ →₀ ℕ, n ≠ 0 → Finsupp.weight wt n = 0 → ‖n.prod fun s k => z s ^ k‖ < 1) →
      ∃ t : Multiplicative X →* Kˣ, ∀ s, ‖(t (Multiplicative.ofAdd (wt s)) : K) * z s‖ < 1 := by sorry
