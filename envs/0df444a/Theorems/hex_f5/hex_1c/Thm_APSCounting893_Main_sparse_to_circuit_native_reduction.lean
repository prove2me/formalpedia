-- Prove2me | Theorems.hex_f5.hex_1c.Thm_APSCounting893_Main_sparse_to_circuit_native_reduction
-- name    : APSCounting893.Main.sparse_to_circuit_native_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:17:58.390236+00:00
-- url     : https://prove2.me/theorems/f51cf1f8-3aee-50d8-9ca1-a988949bb05c
-- title:
--   Uniform polynomial-time sparse-to-circuit APS reduction over every coefficient presentation
-- statement:
--   There is one total polynomial-time function $f$ on binary words that converts every valid tagged sparse system over any supported coefficient-field presentation into a tagged division-free arithmetic circuit over that same presentation:
--   $$
--   f(1\,\Vert\,\operatorname{encode}(P)\,\Vert\,\operatorname{encode}(S))
--   =
--   0\,\Vert\,\operatorname{encode}(P)\,\Vert\,\operatorname{encode}(C).
--   $$
--   The resulting circuit has the same input arity, satisfies the field and polynomial-output promises, and preserves APS in both directions over the actual algebraic closure of the coefficient field. Sparse exponents are binary and are implemented by repeated squaring. Coefficient coordinates and the complete field presentation contribute to input length.
--
--   The machine and its polynomial resource bound are fixed before all fields and systems. The function is total on malformed words, with no correctness promise there. It has no arithmetic, APS or field-validity oracle.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remarks 1.4–1.6 and proof of Theorem 1.3 (sparse binary exponents by repeated squaring), printed pp. 3 and 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.sparse_to_circuit_native_reduction :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (S : SparseSystem n),
        validSparse P S →
        ∃ C : ArithmeticCircuit n, ValidCircuit P C ∧
          (∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) ∧
          f ([true] ++ P.encode ++ encodeSparse S)=[false] ++ P.encode ++ C.encode ∧
          (PolynomialAPS P (circuitPolynomials P C) ↔ PolynomialAPS P (sparsePolynomials P S)) := by sorry
