-- Prove2me | Theorems.hex_df.hex_d7.Thm_GlobalTheory_FiniteLengthCommutant_scalar_of_irred
-- name    : GlobalTheory.FiniteLengthCommutant.scalar_of_irred
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:31:49.337994+00:00
-- url     : https://prove2.me/theorems/dfd75123-99e4-5308-abdb-2bdb9c55260e
-- title:
--   Finite Length Commutant: scalar of irred
-- statement:
--   The Finite Length Commutant construction uses the scalar of irred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L6-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L6-L91

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant

theorem GlobalTheory.FiniteLengthCommutant.scalar_of_irred {V : Type} [AddCommGroup V] [Module ℂ V] (P : Submodule ℂ V → Prop)
    (hrank : Module.rank ℂ V ≤ Cardinal.aleph0) (hirr : ∀ N, P N → N = ⊥ ∨ N = ⊤) (T : Module.End ℂ V)
    (hker : ∀ c : ℂ, P (LinearMap.ker (T - c • 1))) (hran : ∀ c : ℂ, P (LinearMap.range (T - c • 1))) :
    ∃ c : ℂ, T = c • 1 := by sorry
