-- Prove2me | Theorems.hex_ec.hex_5e.Thm_GroundTheory_Automorphic_Sobolev_tupleSymbol_shiftCoeff
-- name    : GroundTheory.Automorphic.Sobolev.tupleSymbol_shiftCoeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:51:53.228947+00:00
-- url     : https://prove2.me/theorems/ec5e909d-782a-51d0-a00f-ae23de456a01
-- title:
--   Sobolev: tuple Symbol shift Coeff
-- statement:
--   The Sobolev construction uses the tuple Symbol shift Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L172-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L172-L183

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.tupleSymbol_shiftCoeff (c : 𝔼 → 𝔼) (m : ℕ) (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ)
    (x ξ : 𝔼) :
    tupleSymbol (m + 1) (shiftCoeff c m a) x ξ =
      (∑ j, ((c x j : ℝ) : ℂ) * ((ξ j : ℝ) : ℂ)) * tupleSymbol m a x ξ := by sorry
