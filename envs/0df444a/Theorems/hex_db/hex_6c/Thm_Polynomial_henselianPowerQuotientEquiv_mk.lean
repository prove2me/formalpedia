-- Prove2me | Theorems.hex_db.hex_6c.Thm_Polynomial_henselianPowerQuotientEquiv_mk
-- name    : Polynomial.henselianPowerQuotientEquiv_mk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T10:04:32.845276+00:00
-- url     : https://prove2.me/theorems/db6c8a7e-c7eb-5048-a564-acaa1d89d4d1
-- title:
--   `henselianPowerQuotientEquiv` on polynomials
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For $R$ henselian local and $p\in R[t]$, `henselianPowerQuotientEquiv R n` sends the class of $p$ in $R\langle t\rangle/(t^n)$ to its class in $R[t]/(t^n)$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Mathlib

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.henselianPowerQuotientEquiv_mk
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) (p : R[X]) :
    henselianPowerQuotientEquiv R n
      (Ideal.Quotient.mk (henselianPowerIdeal R n)
        (algebraMap R[X] (henselianOrigin R) p)) =
      Ideal.Quotient.mk (polynomialPowerIdeal R n) p := by sorry
