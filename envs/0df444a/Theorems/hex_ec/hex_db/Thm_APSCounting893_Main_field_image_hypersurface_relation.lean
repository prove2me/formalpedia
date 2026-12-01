-- Prove2me | Theorems.hex_ec.hex_db.Thm_APSCounting893_Main_field_image_hypersurface_relation
-- name    : APSCounting893.Main.field_image_hypersurface_relation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:13:25.274051+00:00
-- url     : https://prove2.me/theorems/ecdba6f2-f678-5a4b-9333-a66a3fc346a9
-- title:
--   Bounded defining equation for the actual polynomial image hypersurface
-- statement:
--   Let $K$ be an algebraically closed field of arbitrary characteristic, and let $F:K^n\to K^{n+1}$ be a polynomial map with $n\ge1$, coordinate degrees at most $d\ge2$, and image closure $Y$ of dimension $n$. There exists a polynomial $P\in K[y_1,\ldots,y_{n+1}]$ such that
--   $$
--   0<\deg P\le d^n,\qquad P(F)=0,\qquad I(Y)=(P).
--   $$
--   In particular, $P$ is nonzero and generates the actual vanishing ideal of the image closure. This supplies the hypersurface equation whose top homogeneous part controls the exceptional directions for the prescribed linear normalization in Remark 3.16.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 3.16, printed p. 15 (hypersurface defining equation), Section 3 degree bounds, and Remark 6.7, printed p. 27 (arbitrary characteristic), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Degree bound from the polynomial image degree inequality, as used in the source geometric estimates.

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.field_image_hypersurface_relation
    (K : Type) [Field K] [IsAlgClosed K] (F : FieldGeometry.ReducedMap K) :
    ∃ p : Polynomials K (F.n+1), p ≠ 0 ∧ 0 < p.totalDegree ∧
      p.totalDegree ≤ F.d ^ F.n ∧
      eval₂Hom MvPolynomial.C F.F p = 0 ∧
      vanishingIdeal K (imageClosure F.F) = Ideal.span {p} := by sorry
