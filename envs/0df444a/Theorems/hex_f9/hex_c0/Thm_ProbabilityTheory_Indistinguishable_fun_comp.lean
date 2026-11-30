-- Prove2me | Theorems.hex_f9.hex_c0.Thm_ProbabilityTheory_Indistinguishable_fun_comp
-- name    : ProbabilityTheory.Indistinguishable.fun_comp
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:16:58.912631+00:00
-- url     : https://prove2.me/theorems/f9c0d15d-0deb-411c-885f-35ef90e8be7a
-- title:
--   Probability Theory Indistinguishable: fun comp
-- statement:
--   The source theorem `ProbabilityTheory.Indistinguishable.fun_comp` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/Indistinguishable.lean#L65-L68

import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Indistinguishability of processes

In Mathlib, `E`-valued stochastic processes over a probability space `Ω` and indexed by a type `ι`
are represented as a family of `E`-valued random variables `X : ι → Ω → E` rather than as an
`ι → E`-valued random variable, following the convention on paper.

Two stochastic processes are said to be *indistinguishable* if they are almost everywhere equal
as `ι → E`-valued random variable, i.e. `(fun ω t ↦ X t ω) =ᵐ[P] (fun ω t ↦ Y t ω)`. This spelling
creates a lot of friction when manipulating indistinguishable processes, making it harder to use
for instance the `gcongr` tactic.

In this file we introduce a predicate `Indistinguishable P X Y`, denoted `X ≡ᵐ[P] Y`, which states
that `∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω`. The symbol `≡` can be typed with `\==`.

The recommended spelling for `Indistinguishable` in names is `indist`.

-/

public section

open MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y Z : ι → Ω → E}

open ProbabilityTheory.Indistinguishable

protected theorem ProbabilityTheory.Indistinguishable.fun_comp {F : Type*} (h : X ≡ᵐ[P] Y) (f : E → F) :
    (fun t ω ↦ f (X t ω)) ≡ᵐ[P] (fun t ω ↦ f (Y t ω)) := by sorry
