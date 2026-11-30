-- Prove2me | Theorems.hex_e9.hex_1e.Thm_BN_continuous_dotProduct_mulVec
-- name    : BN.continuous_dotProduct_mulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:29.638366+00:00
-- url     : https://prove2.me/theorems/e91e2d1a-bd21-595b-8205-0383c5524807
-- title:
--   BN: continuous dot Product mul Vec
-- statement:
--   The BN construction uses the continuous dot Product mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L55-L57
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L55-L57

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}

theorem BN.continuous_dotProduct_mulVec :
    Continuous fun x : n → ℝ => x ⬝ᵥ B *ᵥ x := by sorry
