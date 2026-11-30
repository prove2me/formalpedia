-- Prove2me | Theorems.hex_f1.hex_92.Thm_APSCounting893_Main_constant_parameter_circuit_evaluation
-- name    : APSCounting893.Main.constant_parameter_circuit_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:16:00.297161+00:00
-- url     : https://prove2.me/theorems/f192748e-485c-5908-8ea5-46d7a33d2b7e
-- title:
--   Coefficient-parameter circuit evaluation
-- statement:
--   Let C be a valid division-free arithmetic circuit over a presented coefficient field P. Let Q be any other presented coefficient field, and let R be a common commutative ring with ring homomorphisms from both fields. Replace every constant gate of C by its coefficient parameter, obtaining Cpar.
--
--   For every original input tuple x and every output index o, assign the new parameter coordinates the images in R of the original constants. Then
--   $$
--   C_{\mathrm{par},Q}(x,\text{constant parameters})_o=C_P(x)_o
--   $$
--   with both sides evaluated in R. In particular, the construction preserves validity over Q and permits coefficient evaluation to be handled separately from the shared arithmetic DAG.
--
--   This assertion gives the semantic part of coefficient lifting. It requires no characteristic assumption on the common ring and does not assert that arbitrary coefficient fields admit homomorphisms into that ring.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, number-field representations and coefficient-field extension, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is a circuit-level parameterization step for lifting power-basis coefficients; compare AGS26, Lemma 6.8, printed p. 50. The constant table and its binary converter implement that step while preserving shared gates.

import Definitions.hex_5e.hex_6a.Def_APSCounting893_Main_ConstantParameterCircuitBuilder
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.constant_parameter_circuit_evaluation {R : Type} [CommRing R]
    (P Q : CoefficientPresentation) {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (coeffP : P.Field →+* R) (coeffQ : Q.Field →+* R) (vars : Fin n → R) :
    let assignment := constantParameterAssignment C.constantLabels vars
      (fun cs => coeffP (P.scalar cs))
    ∀ o : Fin C.outputs.length,
      MvPolynomial.eval₂ coeffQ assignment
        (circuitPolynomials Q (constantParameterCircuit C) o)=
      MvPolynomial.eval₂ coeffP vars (circuitPolynomials P C o) := by sorry
