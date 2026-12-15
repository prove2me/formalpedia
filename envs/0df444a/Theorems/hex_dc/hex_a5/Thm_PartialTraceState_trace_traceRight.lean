-- Prove2me | Theorems.hex_dc.hex_a5.Thm_PartialTraceState_trace_traceRight
-- name    : PartialTraceState.trace_traceRight
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:46:48.473524+00:00
-- url     : https://prove2.me/theorems/dca5528e-7841-5e62-b032-f89205e50852
-- title:
--   The partial trace over the second register preserves the trace
-- statement:
--   Tracing out the second register preserves the trace: for a finite bipartite operator `M` on
--   `H_A ⊗ H_B`, indexed by `A × B`, the reduced operator `Tr_B M` on `H_A` has the same trace as `M`.
--   In coordinates, `(Tr_B M)_{jk} = Σ_h M_{(j,h),(k,h)}`, so `tr (Tr_B M) = Σ_j Σ_h M_{(j,h),(j,h)}`,
--   which is the trace of `M` summed in the order `A` then `B`.
-- source:
--   Derived statements, proved here. Library infrastructure for the partial traces of the QAlgorithms definitions: the two partial traces are trace preserving and positive, and the product of the marginals of a state is a state. Submitted as the closure facts needed to substitute the product of the marginals of a thermal state into the Gibbs variational principle (Wolf, Verstraete, Hastings, Cirac, arXiv:0704.3906v2, p.2).

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement

open scoped Kronecker ComplexOrder Matrix

open QAlgorithms

namespace PartialTraceState

theorem trace_traceRight {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix (A × B) (A × B) ℂ) :
    (traceRight M).trace = M.trace := by sorry

end PartialTraceState
