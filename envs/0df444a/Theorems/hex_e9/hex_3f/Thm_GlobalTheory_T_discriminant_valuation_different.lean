-- Prove2me | Theorems.hex_e9.hex_3f.Thm_GlobalTheory_T_discriminant_valuation_different
-- name    : GlobalTheory.T.discriminant_valuation_different
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:20:32.446116+00:00
-- url     : https://prove2.me/theorems/e93f8902-15f7-40c6-9091-4b4625e70532
-- title:
--   T: discriminant valuation different
-- statement:
--   The T construction uses the discriminant valuation different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DiscriminantValuationDifferentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DiscriminantValuationDifferentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DiscriminantValuationDifferent
import Mathlib
import Definitions.hex_24.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DiscriminantValuationDifferentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.discriminant_valuation_different : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)), P.IsPrime → (p : 𝓞 E) ∈ P → ((padicValInt p (discr E) : ℕ)) * (normalizedFactors (Ideal.span {(p : 𝓞 E)})).count P = (normalizedFactors (differentIdeal ℤ (𝓞 E))).count P * Module.finrank ℚ E := by sorry
