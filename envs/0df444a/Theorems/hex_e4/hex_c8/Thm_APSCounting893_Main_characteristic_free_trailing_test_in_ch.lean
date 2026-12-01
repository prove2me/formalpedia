-- Prove2me | Theorems.hex_e4.hex_c8.Thm_APSCounting893_Main_characteristic_free_trailing_test_in_ch
-- name    : APSCounting893.Main.characteristic_free_trailing_test_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:00:43.287031+00:00
-- url     : https://prove2.me/theorems/e4c815cf-c0d4-5692-a3d4-db724de8da15
-- title:
--   Characteristic-free nested trailing-coefficient testing from coefficient-zero access
-- statement:
--   Let A be a commutative ring and let R_x be a nonzero polynomial in four variables $\epsilon,w,t,T$, indexed by binary words x. Suppose one polynomial in the input length bounds the logarithm of the total degree, and a single language in the Counting Hierarchy decides whether an addressed coefficient of R_x vanishes. Then there is one total language L in the Counting Hierarchy satisfying
--   $$
--   L(x)\quad\Longleftrightarrow\quad
--   (\operatorname{TC}_t\operatorname{TC}_w\operatorname{TC}_{\epsilon}R_x)(0)=0.
--   $$
--   The ring may have arbitrary characteristic. The fixed variable order is epsilon, w, t, with evaluation of every remaining variable at zero. This supplies the trailing test in the finite-field extension of the APS algorithm using only coefficient vanishing, without representing field elements as rational numbers.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 6.5 and its proof, printed p. 26, and Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The coefficient-support argument in that proof applies over any commutative coefficient ring.

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.characteristic_free_trailing_test_in_ch {K : Type} [CommRing K]
    (R : Word → MvPolynomial (Fin 4) K) (c d : ℕ)
    (hNonzero : ∀ x,R x≠0)
    (hDegree : ∀ x,(R x).totalDegree≤2^polyBound c d x.length)
    (Z : Language) (hZ : InCountingHierarchy Z)
    (hZero : ∀ x e,Z (coefficientQuery x e .numerator 0) ↔ (R x).coeff e=0) :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ x,L x ↔ MvPolynomial.eval (fun _=>(0:K)) (nestedTrailing [0,1,2] (R x))=0 := by sorry
