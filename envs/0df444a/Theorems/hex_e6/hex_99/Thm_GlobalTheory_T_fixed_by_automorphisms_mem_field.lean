-- Prove2me | Theorems.hex_e6.hex_99.Thm_GlobalTheory_T_fixed_by_automorphisms_mem_field
-- name    : GlobalTheory.T.fixed_by_automorphisms_mem_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:21:56.859333+00:00
-- url     : https://prove2.me/theorems/e699c931-0164-47d7-81b1-88d53418bd43
-- title:
--   T: fixed by automorphisms mem field
-- statement:
--   The T construction uses the fixed by automorphisms mem field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemFieldStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemFieldStatement.lean#L6-L7

import Mathlib
import Definitions.hex_cc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemField
import Mathlib
import Definitions.hex_fe.hex_12.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fixed_by_automorphisms_mem_field : ∀ (F : IntermediateField ℚ ℂ) (c : ℂ), FiniteDimensional ℚ F → (∀ g : ℂ ≃+* ℂ, (∀ a ∈ F, g a = a) → g c = c) → c ∈ F := by sorry
