-- Prove2me | Theorems.hex_ef.hex_81.Thm_Polynomial_henselianOrigin_isDomain_and_isIntegrallyClosed
-- name    : Polynomial.henselianOrigin_isDomain_and_isIntegrallyClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:06.733965+00:00
-- url     : https://prove2.me/theorems/ef81200f-8643-5937-89e4-77f31be820ec
-- title:
--   $R\langle t\rangle$ is a normal domain
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. If $R$ is a local integrally closed domain, so is $R\langle t\rangle$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.8 (tag 030A), p. 82. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 46.6 (tag 06DI), p. 115. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 (reductions to $A$ normal; $A\{t\}\otimes_AA'=A'\{t\}$; the $t$-adic completion of $A'\{t\}$ is $A'[[t]]$), p. 77 (PDF p. 93). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation

set_option autoImplicit false
universe u

theorem Polynomial.henselianOrigin_isDomain_and_isIntegrallyClosed
    (R : Type u) [instRing : CommRing R] [instLocal : IsLocalRing R]
    [instDomain : IsDomain R] [instNormal : IsIntegrallyClosed R] :
    IsDomain (Polynomial.henselianOrigin R) ∧
      IsIntegrallyClosed (Polynomial.henselianOrigin R) := by sorry
