-- Prove2me | Theorems.hex_e7.hex_39.Thm_ElliottHalberstam_norm_psiChar_sub_primitive_le
-- name    : ElliottHalberstam.norm_psiChar_sub_primitive_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:47:03.246485+00:00
-- url     : https://prove2.me/theorems/e739e8fb-da28-56a2-8984-494ed2a1c47b
-- title:
--   ψ(x, χ) and ψ(x, χ*) differ by at most the prime powers sharing a factor with q
-- statement:
--   For a Dirichlet character $\chi$ modulo $q$, with $\chi^*$ the primitive character inducing it, and real $x$,
--   $$|\psi(x,\chi) - \psi(x,\chi^*)| \le \sum_{\substack{n \le x\\ (n,q) > 1}}\Lambda(n),$$
--   where $\psi(x,\chi) = \sum_{n\le x}\Lambda(n)\chi(n)$.
--
--   _Role:_ the cost of replacing a character by the primitive character inducing it.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PrimitiveReduction.lean#L20-L38

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.norm_psiChar_sub_primitive_le {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖psiChar x χ - psiChar x χ.primitiveCharacter‖ ≤
      ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n := by sorry
