-- Prove2me | Theorems.hex_ef.hex_41.Thm_BN_lambda1_nonneg
-- name    : BN.lambda1_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:28.057641+00:00
-- url     : https://prove2.me/theorems/ef41a04b-a628-52af-ad79-1a9037c823b2
-- title:
--   BN: lambda1 nonneg
-- statement:
--   **SP17.** The largest adjacency eigenvalue is nonnegative.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L319-L333
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L319-L333

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem BN.lambda1_nonneg [Nonempty V] : 0 ≤ lambda1 G := by sorry
