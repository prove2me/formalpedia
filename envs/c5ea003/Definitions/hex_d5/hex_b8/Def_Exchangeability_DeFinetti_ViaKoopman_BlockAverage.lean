-- Prove2me | Definitions.hex_d5.hex_b8.Def_Exchangeability_DeFinetti_ViaKoopman_BlockAverage
-- name    : Exchangeability_DeFinetti_ViaKoopman_BlockAverage
-- status  : Definition
-- author  : @timmy
-- created : 2026-12-02T15:57:15.961224+00:00
-- url     : https://prove2.me/theorems/d5b8fd74-1125-5f13-b866-a5af5a67878d
-- title:
--   BDD library: Exchangeability DeFinetti ViaKoopman BlockAverage
-- statement:
--   Core definitions and structural lemmas of the binary decision diagram library (`Exchangeability_DeFinetti_ViaKoopman_BlockAverage`), machine-checked in Lean 4 against Mathlib. See the linked source module.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Definitions.hex_99.hex_0d.Def_Exchangeability_ConditionallyIID
import Definitions.hex_66.hex_ca.Def_Exchangeability_Contractability
import Definitions.hex_d8.hex_21.Def_Exchangeability_Core
import Definitions.hex_84.hex_a2.Def_Exchangeability_DeFinetti_ViaKoopman_BlockInjection
import Definitions.hex_3d.hex_af.Def_Exchangeability_DeFinetti_ViaKoopman_CylinderFunctions
import Definitions.hex_51.hex_47.Def_Exchangeability_DeFinetti_ViaKoopman_DirectingKernel
import Definitions.hex_ff.hex_da.Def_Exchangeability_DeFinetti_ViaKoopman_InfraCore
import Definitions.hex_ef.hex_5a.Def_Exchangeability_Ergodic_InvariantSigma
import Definitions.hex_4c.hex_fe.Def_Exchangeability_Ergodic_KoopmanMeanErgodic
import Definitions.hex_db.hex_80.Def_Exchangeability_Ergodic_ProjectionLemmas
import Definitions.hex_c7.hex_81.Def_Exchangeability_Ergodic_ShiftInvariantRepresentatives
import Definitions.hex_56.hex_d8.Def_Exchangeability_Ergodic_ShiftInvariantSigma
import Definitions.hex_22.hex_73.Def_Exchangeability_PathSpace_CylinderHelpers
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift
import Definitions.hex_aa.hex_77.Def_Exchangeability_Probability_InfiniteProduct
import Definitions.hex_b9.hex_0f.Def_Exchangeability_Tail_TailSigma
import Definitions.hex_79.hex_90.Def_Exchangeability_Util_StrictMono

set_option autoImplicit true


namespace BigOperators
end BigOperators
namespace Exchangeability.DeFinetti
end Exchangeability.DeFinetti
namespace Exchangeability.Ergodic
end Exchangeability.Ergodic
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
open Filter MeasureTheory
open MeasureTheory Filter Topology ProbabilityTheory
open Exchangeability.Ergodic
open Exchangeability.PathSpace
open Exchangeability.DeFinetti
open scoped BigOperators
variable {α : Type*} [MeasurableSpace α]
variable {μ : Measure (Ω[α])} [IsProbabilityMeasure μ] [StandardBorelSpace α]

/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Block Averages for Contractable Factorization

This file defines block averages and proves their L¹ convergence to conditional expectations.
These are the foundational lemmas for the disjoint-block averaging argument in Kallenberg's
"first proof" of de Finetti's theorem.

## Main definitions

* `blockAvg m n k f ω`: Block average of `f` at position `k` with `m` blocks of size `n`.
  Computes `(1/n) * ∑_{j=0}^{n-1} f(ω(k*n + j))`.

## Main results

* `blockAvg_tendsto_condExp`: Block averages converge L¹ to conditional expectation.
* `integral_prod_reindex_of_contractable`: Contractability gives integral equality under reindexing.
* `integral_prod_eq_integral_blockAvg`: Averaging over choice functions yields block averages.

## References

* Kallenberg (2005), *Probabilistic Symmetries and Invariance Principles*, Chapter 1
-/


noncomputable section

namespace Exchangeability.DeFinetti.ViaKoopman



-- Short notation for shift-invariant σ-algebra (used throughout this file)

/-! ### Block Average Definition -/

/-- Block average of function `f` at position `k` with `m` blocks of size `n`.

For coordinate `k < m`, computes the average of `f(ω(k*n + j))` over `j ∈ {0, ..., n-1}`.
This is the Cesàro average of `f` starting at coordinate `k*n`. -/
def blockAvg (m n : ℕ) (k : Fin m) (f : α → ℝ) (ω : ℕ → α) : ℝ :=
  if _hn : n = 0 then 0
  else (1 / (n : ℝ)) * (Finset.range n).sum (fun j => f (ω (k.val * n + j)))



/-! ### Block Average and Shifted Cesàro Averages -/



/-! ### Measurability of Block Averages -/





/-! ### Block Average L¹ Convergence

The key observation is that block average at position k is a Cesàro average starting at k*n.
By `condexp_precomp_iterate_eq`, the conditional expectation of `f(ω(k*n))` equals CE[f(ω₀) | mSI].
The existing Cesàro convergence machinery then gives L¹ convergence. -/

section BlockAvgConvergence




end BlockAvgConvergence

/-! ### Contractability and Block Average Factorization

The core of Kallenberg's first proof: contractability gives integral factorization
via averaging over all choice functions. -/

section Contractability






end Contractability

end Exchangeability.DeFinetti.ViaKoopman


