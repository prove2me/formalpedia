-- Prove2me | Theorems.hex_e0.hex_e4.Thm_PartialTraceState_posSemidef_traceLeft
-- name    : PartialTraceState.posSemidef_traceLeft
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:46:49.138093+00:00
-- url     : https://prove2.me/theorems/e0e47165-1d1c-5ac8-9f54-88a49175c826
-- title:
--   The partial trace over the first register preserves positive semidefiniteness
-- statement:
--   The partial trace over the first register maps positive semidefinite operators to positive
--   semidefinite operators: if `M ⪰ 0` on `H_A ⊗ H_B` then `Tr_A M ⪰ 0` on `H_B`. This is the mirror
--   image of the statement for `Tr_B`, obtained by exchanging the two registers, an exchange that
--   preserves positivity because it is a unitary relabelling of the index set.
-- source:
--   Derived statements, proved here. Library infrastructure for the partial traces of the QAlgorithms definitions: the two partial traces are trace preserving and positive, and the product of the marginals of a state is a state. Submitted as the closure facts needed to substitute the product of the marginals of a thermal state into the Gibbs variational principle (Wolf, Verstraete, Hastings, Cirac, arXiv:0704.3906v2, p.2).

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement

open scoped Kronecker ComplexOrder Matrix

open QAlgorithms

namespace PartialTraceState

theorem posSemidef_traceLeft {A B : Type*} [Fintype A] [Fintype B]
    {M : Matrix (A × B) (A × B) ℂ} (hM : M.PosSemidef) :
    (traceLeft M).PosSemidef := by sorry

end PartialTraceState
