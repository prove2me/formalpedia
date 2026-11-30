-- Prove2me | Theorems.hex_f6.hex_74.Thm_APSCounting893_Main_aps_rational_in_counting_hierarchy
-- name    : APSCounting893.Main.aps_rational_in_counting_hierarchy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:10:59.985324+00:00
-- url     : https://prove2.me/theorems/f6747775-c3d0-50e7-a844-7324868ac2e6
-- title:
--   Rational approximate polynomial satisfiability is in CH
-- statement:
--   There is one total language $L$ at one fixed level of the Counting Hierarchy that decides approximate polynomial satisfiability for both rational arithmetic circuits and rational sparse systems:
--   $$
--   L(0\,\Vert\,\operatorname{encode}(\mathbb Q)\,\Vert\,\operatorname{encode}(C))
--   \iff \operatorname{APS}(C),
--   $$
--   and
--   $$
--   L(1\,\Vert\,\operatorname{encode}(\mathbb Q)\,\Vert\,\operatorname{encode}(S))
--   \iff \operatorname{APS}(S).
--   $$
--   The circuit equivalence holds for every semantically valid rational circuit, including division gates and arbitrary nominal input arity. The sparse equivalence holds for every valid rational sparse system with binary exponents. APS means origin membership in the Zariski closure of the represented polynomial image over the actual algebraic closure of $\mathbb Q$.
--
--   The language and its hierarchy level precede all inputs. There is no polynomial-degree or coefficient-height promise, and answers on malformed or semantically invalid inputs are unrestricted. This is the rational case of the main theorem; coefficient-field extensions are separate assertions.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3, Remarks 1.4–1.6 and its proof, printed pp. 3 and 26–27; Proposition 3.14 and Lemmas 6.1, 6.5. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.aps_rational_in_counting_hierarchy :
    ∃ L : Language,InCountingHierarchy L ∧
      (∀ (n : ℕ) (C : ArithmeticCircuit n),ValidCircuit .rational C →
        (L ([false]++CoefficientPresentation.rational.encode++C.encode) ↔
          PolynomialAPS .rational (circuitPolynomials .rational C))) ∧
      (∀ (n : ℕ) (S : SparseSystem n),validSparse .rational S →
        (L ([true]++CoefficientPresentation.rational.encode++encodeSparse S) ↔
          PolynomialAPS .rational (sparsePolynomials .rational S))) := by sorry
