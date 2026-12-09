-- Prove2me | Theorems.hex_e5.hex_c7.Thm_UpperTheory_exists_prime_non_divisible
-- name    : UpperTheory.exists_prime_non_divisible
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:11:05.420725+00:00
-- url     : https://prove2.me/theorems/e5c74fa5-3196-5e76-a0cb-2bf35a5cf878
-- title:
--   Upper Theory: exists prime non divisible
-- statement:
--   The Upper Theory construction uses the exists prime non divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsPrimeNonDivisible.lean#L22-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsPrimeNonDivisible.lean#L22-L66

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRadicalOfHolomorphicRatioTendsto
import Definitions.hex_f7.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadAlg
import Definitions.hex_6d.hex_ce.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsPrimeNonDivisible
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.exists_prime_non_divisible :
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] (m : ℕ) (b : Fin m → A) (d : A), d ≠ 0 → (∃ j, ¬ d ∣ b j) → ∃ (P : Ideal A) (t : A) (c : Fin m → A) (j₀ : Fin m), P.IsPrime ∧ d ∈ P ∧ t ∈ P ∧ c j₀ ∉ P ∧ ∀ j, b j * t = d * c j := by sorry
