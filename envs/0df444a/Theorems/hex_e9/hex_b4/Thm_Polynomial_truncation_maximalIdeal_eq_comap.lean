-- Prove2me | Theorems.hex_e9.hex_b4.Thm_Polynomial_truncation_maximalIdeal_eq_comap
-- name    : Polynomial.truncation_maximalIdeal_eq_comap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:44:00.989508+00:00
-- url     : https://prove2.me/theorems/e9b4142d-a5ca-5bfe-af12-f5676e83e39c
-- title:
--   The maximal ideal of $R[t]/(t^{n+1})$ as a preimage
-- statement:
--   For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For $R$ local, the maximal ideal of $R[t]/(t^{n+1})$ is the preimage of $\mathfrak m_R$ under the augmentation.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_d1.hex_17.Thm_Polynomial_truncation_isLocalRing
import Mathlib

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.truncation_maximalIdeal_eq_comap
    (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) :
    letI _localTruncation : IsLocalRing (truncationRing R n) := truncation_isLocalRing R n
    IsLocalRing.maximalIdeal (truncationRing R n) =
      (IsLocalRing.maximalIdeal R).comap (truncationAugmentation R n) := by sorry
