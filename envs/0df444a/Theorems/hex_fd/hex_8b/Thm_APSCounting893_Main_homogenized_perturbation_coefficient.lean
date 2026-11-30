-- Prove2me | Theorems.hex_fd.hex_8b.Thm_APSCounting893_Main_homogenized_perturbation_coefficient
-- name    : APSCounting893.Main.homogenized_perturbation_coefficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:10.065133+00:00
-- url     : https://prove2.me/theorems/fd8babd1-a2cf-541f-90ca-558dcb8948ad
-- title:
--   Coefficient lookup after homogenization and monomial perturbation
-- statement:
--   Let $K$ be a commutative ring, let $p\in K[X_1,\ldots,X_n]$, let $d\in\mathbb N$, and let $\eta\in K$. Homogenize every monomial $X^e$ by inserting $Z_0^{d-|e|}$, using truncated natural subtraction when $|e|>d$, and add the perturbation $\eta Z_i^d$. For any exponent $a\in\mathbb N^{n+1}$, let $e_j=a_{j+1}$. Then
--   $$[Z^a]\bigl(p^{\mathrm h}+\eta Z_i^d\bigr)=\mathbf1_{a_0=d-|e|}\,[X^e]p+\mathbf1_{a=d\mathbf e_i}\,\eta.$$
--   For the usual homogeneous construction one takes $d\ge\deg p$. This identity also holds for the platform's total homogenization operation without that restriction. It supplies exact sparse coefficient lookup for the homogenized and perturbed equations in the source's resultant construction; it neither expands the input polynomial nor assumes a resultant factorization.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 4.3, printed/PDF p. 20, equation (4.4), and Section 5.1, printed/PDF p. 21, monomial perturbation preceding equations (5.2)–(5.3); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The displayed coefficient identity is derived directly from those explicit polynomial definitions.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.homogenized_perturbation_coefficient {K : Type} [CommRing K] {n : ℕ}
    (d : ℕ) (p : MvPolynomial (Fin n) K) (eta : K) (i : Fin n)
    (a : Fin (n+1) →₀ ℕ) (e : Fin n →₀ ℕ) (he : ∀ j,e j=a j.succ) :
    (homogenizeAll d p+MvPolynomial.C eta*MvPolynomial.X i.succ^d).coeff a=
      (if a 0=d-e.sum (fun _ k=>k) then p.coeff e else 0)+
      (if Finsupp.single i.succ d=a then eta else 0) := by sorry
