-- Prove2me | Theorems.hex_fe.hex_1b.Thm_APSCounting893_Main_number_field_weighted_coefficient_lift_aps
-- name    : APSCounting893.Main.number_field_weighted_coefficient_lift_aps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:45:39.432918+00:00
-- url     : https://prove2.me/theorems/fe1bf443-ff7d-5cf6-9cbf-611a78ec3986
-- title:
--   Number-field APS equals rational APS of the weighted coefficient lift
-- statement:
--   Let $K=\mathbb Q[\alpha]$ be presented by an irreducible defining polynomial $f\in\mathbb Q[T]$. Let $C$ be a valid division-free circuit over $K$, representing $F:\overline K^n\to\overline K^m$. Construct the rational coefficient-lift circuit by replacing every power-basis constant with its polynomial in a new input $z$; write $\widetilde F(x,z)$ for its output map. Fix $D$ bounding every output degree of this actual lifted circuit, and put $d=\deg f$.
--
--   Define the rational polynomial system
--   $$
--   G(x,z)=\left(\widetilde F(x,z),\ f(z),\
--   \bigl(f(z)x_i^{dD}\bigr)_{i=1}^n,\ f(z)z^{dD}\right).
--   $$
--   Then
--   $$
--   \operatorname{APS}_{\mathbb Q}(G)
--   \iff
--   \operatorname{APS}_{K}(F).
--   $$
--   Both sides use image closure over the actual algebraic closure of the indicated coefficient field. The defining polynomial need not be monic, and approximate input coordinates need not remain bounded.
--
--   This is the complete geometric correctness assertion for the weighted reduction from number-field APS to rational APS. It uses the actual shared coefficient-lift circuit and all pole-control outputs. A uniform circuit realization and encoding of the weighted outputs are separate computational obligations.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, number-field extension; Theorem 3.11, printed p. 13, approximate vanishing and closure; Proposition 4.5, printed p. 18, residue specialization. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The weighted reduction is a derived implementation of the coefficient-field extension, combining the proved weighted specialization equivalence with coefficient lifting as in AGS26 Lemma 6.8, printed p. 50.

import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.number_field_weighted_coefficient_lift_aps
    (f : Polynomial ℚ) (hf : Irreducible f) {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.number f hf) C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (D : ℕ)
    (hDegree : ∀ k,(circuitPolynomials .rational (coefficientLiftCircuit C) k).totalDegree≤D) :
    PolynomialAPS .rational (weightedParameterSystem (K:=ℚ)
      (fun k => circuitPolynomials .rational (coefficientLiftCircuit C) k) f (Fin.last n) D) ↔
      PolynomialAPS (.number f hf) (circuitPolynomials (.number f hf) C) := by sorry
