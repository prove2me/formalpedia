-- Prove2me | Theorems.hex_e3.hex_be.Thm_APSCounting893_Main_auxiliary_resultant_nonzero_any_field
-- name    : APSCounting893.Main.auxiliary_resultant_nonzero_any_field
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:43:54.67716+00:00
-- url     : https://prove2.me/theorems/e3be8cf2-2fca-58b9-9e82-a1fd59e04810
-- title:
--   The actual auxiliary resultant is nonzero for every sample over every field
-- statement:
--   Let $K$ be any field, let $F:K^n\to K^{n+1}$ be any polynomial map, and let $c,\alpha,\lambda$ be arbitrary tuples of coefficients. For each actual graph-line equation choose a positive homogenizing degree at least its total degree. The specified perturbed auxiliary resultant satisfies
--   $$
--   R(\epsilon,w,t,T)\ne0.
--   $$
--   No normalization or successful-sample condition is required. Thus all successive trailing extractions are defined even for unsuccessful choices of the sampled geometric parameters. This is the nonvanishing assertion of Remark 6.3, valid also for the coefficient fields of Remark 6.7.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.3, printed p. 25; equations (5.2)–(5.3), printed p. 21; Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.auxiliary_resultant_nonzero_any_field
    (K : Type) [Field K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lam : Fin (n+1) → K) (d : Fin (n+(n+1)) → ℕ)
    (hd : ∀ i, 0 < d i ∧ (auxiliaryEquation F c alpha i).totalDegree ≤ d i) :
    auxiliaryResultant F c alpha lam d ≠ 0 := by sorry
