-- Prove2me | Theorems.hex_ed.hex_82.Thm_ProbDistribution_constant_of_exists_one
-- name    : ProbDistribution.constant_of_exists_one
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:46:00.764147+00:00
-- url     : https://prove2.me/theorems/ed829a6f-8805-4705-a66c-c62d86dcb74c
-- title:
--   A finite probability distribution with a unit mass is a point mass
-- statement:
--   Let $A$ be a finite set, $p$ a probability distribution on $A$, and $x\in A$. If $p(x)=1$, then $p$ is the point mass at $x$. Equivalently, $p(y)=0$ for every $y\ne x$.
--
--   This characterizes distributions that assign probability one to a single outcome.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/QuantumInfo/ClassicalInfo/Distribution.lean#L105-L120

import Definitions.hex_4d.hex_81.Def_QuantumInfo_ClassicalInfo_Distribution
import Definitions.hex_7a.hex_4c.Def_QuantumInfo_ClassicalInfo_Prob
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-! # Distributions on finite sets

We define the type `Distribution α` on a `Fintype α`. By restricting ourselves to distributoins on
finite types, a lot of notation and casts are greatly simplified.
This suffices for (most) finite-dimensional quantum theory.

-/

open NNReal

open Classical

open BigOperators

open ProbDistribution

variable {α β : Type*} [Fintype α] [Fintype β]

theorem ProbDistribution.constant_of_exists_one {D : ProbDistribution α} {x : α} (h : D x = 1) :
    D = ProbDistribution.constant x := by sorry
