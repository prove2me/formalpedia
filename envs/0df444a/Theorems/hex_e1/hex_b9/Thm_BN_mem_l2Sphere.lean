-- Prove2me | Theorems.hex_e1.hex_b9.Thm_BN_mem_l2Sphere
-- name    : BN.mem_l2Sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:48.920559+00:00
-- url     : https://prove2.me/theorems/e1b9745b-894d-5c0c-9ed3-0085822e531d
-- title:
--   BN: mem l2 Sphere
-- statement:
--   The BN construction uses the mem l2 Sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L31-L31
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L31-L31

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

theorem BN.mem_l2Sphere {x : n → ℝ} : x ∈ l2Sphere ↔ ∑ i, x i ^ 2 = 1 := by sorry
