-- Prove2me | Theorems.hex_e4.hex_0d.Thm_APSCounting893_Main_varying_field_trailing_test_in_ch
-- name    : APSCounting893.Main.varying_field_trailing_test_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:31:47.31346+00:00
-- url     : https://prove2.me/theorems/e40d8074-f7da-591f-93e0-470b36ebbf5b
-- title:
--   Uniform trailing test when the coefficient field varies with the encoded input
-- statement:
--   For each finite binary input word $x$, let $K_x$ be a commutative ring and let $R_x\in K_x[\epsilon,w,t,T]$ be nonzero. Assume one common singly exponential bound on the total degrees. Suppose one language in the Counting Hierarchy answers every coefficient-zero query for these polynomials, with the input word explicitly delimited in the query. Then one language in the Counting Hierarchy answers
--   $$
--   \left(\operatorname{TC}_t\operatorname{TC}_w\operatorname{TC}_\epsilon R_x\right)(0)=0
--   $$
--   for every input $x$.
--   The hierarchy level and language are fixed before the inputs. In particular, the prime, extension degree, and coefficient field may vary with the input. This is the uniform coefficient-zero form of Lemma 6.5 used for the finite-field extension in Remark 6.7; no numerical coefficient-size assumption is needed once the stated coefficient-zero oracle is supplied.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 6.5 and its lexicographic coefficient-zero proof, printed p. 26; Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.varying_field_trailing_test_in_ch
    (K : Word → Type) [∀ x, CommRing (K x)]
    (R : ∀ x : Word, MvPolynomial (Fin 4) (K x)) (c d : ℕ)
    (hNonzero : ∀ x, R x ≠ 0)
    (hDegree : ∀ x, (R x).totalDegree ≤ 2^polyBound c d x.length)
    (Z : Language) (hZ : InCountingHierarchy Z)
    (hZero : ∀ x e, Z (coefficientQuery x e .numerator 0) ↔ (R x).coeff e = 0) :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ x, L x ↔ MvPolynomial.eval (fun _ => (0 : K x))
        (nestedTrailing [0,1,2] (R x)) = 0 := by sorry
