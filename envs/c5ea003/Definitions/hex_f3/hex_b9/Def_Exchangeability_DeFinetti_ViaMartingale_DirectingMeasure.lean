-- Prove2me | Definitions.hex_f3.hex_b9.Def_Exchangeability_DeFinetti_ViaMartingale_DirectingMeasure
-- name    : Exchangeability_DeFinetti_ViaMartingale_DirectingMeasure
-- status  : Definition
-- author  : @timmy
-- created : 2026-12-01T15:57:51.052153+00:00
-- url     : https://prove2.me/theorems/f3b95916-d1ee-565c-82f8-e4fe7fc1b1c2
-- title:
--   BDD library: Exchangeability DeFinetti ViaMartingale DirectingMeasure
-- statement:
--   Core definitions and structural lemmas of the binary decision diagram library (`Exchangeability_DeFinetti_ViaMartingale_DirectingMeasure`), machine-checked in Lean 4 against Mathlib. See the linked source module.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Condexp
import Definitions.hex_66.hex_ca.Def_Exchangeability_Contractability
import Definitions.hex_d8.hex_21.Def_Exchangeability_Core
import Definitions.hex_58.hex_2e.Def_Exchangeability_DeFinetti_ViaMartingale_FutureFiltration
import Definitions.hex_3f.hex_d8.Def_Exchangeability_DeFinetti_ViaMartingale_RevFiltration
import Definitions.hex_61.hex_30.Def_Exchangeability_DeFinetti_ViaMartingale_ShiftOperations
import Definitions.hex_22.hex_73.Def_Exchangeability_PathSpace_CylinderHelpers
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift
import Definitions.hex_aa.hex_77.Def_Exchangeability_Probability_InfiniteProduct
import Definitions.hex_5c.hex_7b.Def_Exchangeability_Probability_Martingale_Crossings_Pathwise
import Definitions.hex_fe.hex_68.Def_Exchangeability_Probability_Martingale_Reverse
import Definitions.hex_76.hex_46.Def_Exchangeability_Probability_TimeReversalCrossing
import Definitions.hex_b9.hex_0f.Def_Exchangeability_Tail_TailSigma
import Definitions.hex_79.hex_90.Def_Exchangeability_Util_StrictMono

set_option autoImplicit true

namespace MeasureTheory
end MeasureTheory
namespace ProbabilityTheory
end ProbabilityTheory
/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Directing Measure Construction

From conditional expectations on indicators, we build a measurable family
of probability measures `ν : Ω → Measure α`.

The construction uses the standard Borel machinery: for each `ω`, define
`ν ω` to be the unique probability measure satisfying
`ν ω B = E[1_{X₀∈B} | 𝒯_X](ω)` for all measurable `B`.

This requires StandardBorelSpace assumption on α to ensure existence.

## Main definitions

* `directingMeasure X hX ω` - The directing measure at ω

## Main results

* `directingMeasure_isProb` - Each directing measure is a probability measure
* `directingMeasure_measurable_eval` - Directing measure is measurable in ω
* `directingMeasure_X0_marginal` - ν ω B = E[1_{X₀∈B} | tail](ω) a.e.
* `conditional_law_eq_directingMeasure` - All X_n have directing measure as conditional law
-/

noncomputable section
open scoped MeasureTheory
open MeasureTheory ProbabilityTheory

namespace Exchangeability.DeFinetti.ViaMartingale

/-! ### Directing measure construction -/

section Directing

/-- **Directing measure**: conditional distribution of `X₀` given the tail σ-algebra.

Constructed using `condExpKernel` API: for each ω, evaluate the conditional expectation kernel
at ω to get a measure on Ω, then push forward along X₀.

Concretely: `directingMeasure ω = (condExpKernel μ (tailSigma X) ω).map (X 0)`
-/
noncomputable def directingMeasure
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Type*} [MeasurableSpace α]
    (X : ℕ → Ω → α) (_hX : ∀ n, Measurable (X n)) (ω : Ω) : Measure α :=
  (ProbabilityTheory.condExpKernel μ (tailSigma X) ω).map (X 0)







end Directing

/-! ### Conditional law equality -/





end Exchangeability.DeFinetti.ViaMartingale


