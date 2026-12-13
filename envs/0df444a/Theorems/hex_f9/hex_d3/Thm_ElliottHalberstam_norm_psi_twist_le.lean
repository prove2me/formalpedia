-- Prove2me | Theorems.hex_f9.hex_d3.Thm_ElliottHalberstam_norm_psi_twist_le
-- name    : ElliottHalberstam.norm_psi_twist_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:43:32.455214+00:00
-- url     : https://prove2.me/theorems/f9d36dae-32ad-582c-a4e0-6143b99d5c3f
-- title:
--   Vaughan's identity applied to ψ(N, χ)
-- statement:
--   For a non-principal Dirichlet character $\chi$ modulo $q \ge 1$ and $U, V, N \in \mathbb{N}$,
--   $$\Big|\sum_{n=1}^{N}\Lambda(n)\chi(n)\Big| \le \psi(V) + Uq\log N + Uq\,\psi(V) + \Big|\sum_{n=1}^{N}(\mu_{>U} * \Lambda_{>V} * \zeta)(n)\chi(n)\Big|,$$
--   where $\psi(V) = \sum_{e \le V}\Lambda(e)$, $f_{>U}$ is $f$ restricted to $n > U$ and $\zeta \equiv 1$.
--
--   _Role:_ splits $\psi(N,\chi)$ into trivially bounded terms, type I terms and the type II term.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PrimitiveSum.lean#L24-L76

import Mathlib
import Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam

theorem ElliottHalberstam.norm_psi_twist_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (U V N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      ∑ e ∈ Ioc 0 V, Λ e + U * (q * Real.log N) + U * (q * ∑ e ∈ Ioc 0 V, Λ e) +
        ‖∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
          (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ := by sorry
