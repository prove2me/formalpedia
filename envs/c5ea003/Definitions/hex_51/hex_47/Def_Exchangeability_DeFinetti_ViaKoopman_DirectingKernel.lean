-- Prove2me | Definitions.hex_51.hex_47.Def_Exchangeability_DeFinetti_ViaKoopman_DirectingKernel
-- name    : Exchangeability_DeFinetti_ViaKoopman_DirectingKernel
-- status  : Definition
-- author  : @timmy
-- created : 2026-12-01T15:55:47.457825+00:00
-- url     : https://prove2.me/theorems/5147f116-20da-50a7-846e-01861ec4fdae
-- title:
--   BDD library: Exchangeability DeFinetti ViaKoopman DirectingKernel
-- statement:
--   Core definitions and structural lemmas of the binary decision diagram library (`Exchangeability_DeFinetti_ViaKoopman_DirectingKernel`), machine-checked in Lean 4 against Mathlib. See the linked source module.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.Probability.Kernel.Condexp
import Definitions.hex_56.hex_d8.Def_Exchangeability_Ergodic_ShiftInvariantSigma
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift

set_option autoImplicit true

namespace Exchangeability.DeFinetti
end Exchangeability.DeFinetti
namespace Exchangeability.PathSpace
end Exchangeability.PathSpace
namespace Filter
end Filter
namespace MeasureTheory
end MeasureTheory
namespace ProbabilityTheory
end ProbabilityTheory
namespace Topology
end Topology
/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Directing Kernel for de Finetti's Theorem

This file defines the directing kernel `ν` for de Finetti's theorem. The kernel gives
the conditional distribution of the first coordinate given the shift-invariant σ-algebra.

## Main definitions

* `π0`: Projection onto the first coordinate
* `rcdKernel`: Regular conditional distribution kernel
* `ν`: The directing measure as a function `Ω[α] → Measure α`

## Main results

* `integral_ν_eq_integral_condExpKernel`: Key bridge lemma relating integrals against ν
  to integrals against the conditional expectation kernel

## References

* Kallenberg (2005), *Probabilistic Symmetries and Invariance Principles*, Chapter 1
-/

open MeasureTheory Filter Topology ProbabilityTheory

noncomputable section

namespace Exchangeability.DeFinetti.ViaKoopman

open Exchangeability.DeFinetti (shiftInvariantSigma shiftInvariantSigma_le)
open Exchangeability.PathSpace

variable {α : Type*} [MeasurableSpace α]

-- Short notation for shift-invariant σ-algebra

/-! ## Coordinate projection -/

/-- Projection onto the first coordinate. -/
def π0 : Ω[α] → α := fun ω => ω 0

@[fun_prop]
lemma measurable_pi0 : Measurable (π0 (α := α)) := measurable_pi_apply 0

/-! ## Regular conditional distribution kernel -/

/-- Regular conditional distribution kernel constructed via condExpKernel.

This is the kernel giving the conditional distribution of the first coordinate
given the tail σ-algebra.
-/
noncomputable def rcdKernel {μ : Measure (Ω[α])} [IsProbabilityMeasure μ]
    [StandardBorelSpace α] : Kernel (Ω[α]) α :=
  Kernel.comap ((condExpKernel μ (shiftInvariantSigma (α := α))).map (π0 (α := α)))
    id (measurable_id'' (shiftInvariantSigma_le (α := α)))

instance rcdKernel_isMarkovKernel {μ : Measure (Ω[α])} [IsProbabilityMeasure μ]
    [StandardBorelSpace α] : IsMarkovKernel (rcdKernel (μ := μ)) := by
  unfold rcdKernel
  haveI : IsMarkovKernel ((condExpKernel μ (shiftInvariantSigma (α := α))).map (π0 (α := α))) :=
    Kernel.IsMarkovKernel.map _ (measurable_pi0 (α := α))
  exact Kernel.IsMarkovKernel.comap _ (measurable_id'' (shiftInvariantSigma_le (α := α)))

/-- The regular conditional distribution as a function assigning to each point
a probability measure on α. -/
noncomputable def ν {μ : Measure (Ω[α])} [IsProbabilityMeasure μ]
    [StandardBorelSpace α] : Ω[α] → Measure α :=
  fun ω => (rcdKernel (μ := μ)) ω



/-- ν ω is a probability measure for each ω. -/
instance ν_isProbabilityMeasure
    {μ : Measure (Ω[α])} [IsProbabilityMeasure μ] [StandardBorelSpace α]
    (ω : Ω[α]) : IsProbabilityMeasure (ν (μ := μ) ω) := by
  unfold ν
  infer_instance

/-! ## Bridge lemmas -/



end Exchangeability.DeFinetti.ViaKoopman


