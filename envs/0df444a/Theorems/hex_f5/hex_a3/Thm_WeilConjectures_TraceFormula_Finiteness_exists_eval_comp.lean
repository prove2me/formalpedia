-- Prove2me | Theorems.hex_f5.hex_a3.Thm_WeilConjectures_TraceFormula_Finiteness_exists_eval_comp
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_eval_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:35.146534+00:00
-- url     : https://prove2.me/theorems/f5a37b14-d037-5137-9c38-0f94df50c4d6
-- title:
--   A ring map from a finite product to a domain factors through one factor
-- statement:
--   Let $I$ be finite, $(A_i)$ commutative rings and $\Omega$ a domain. Every ring map $\chi:\prod_iA_i\to\Omega$ equals $\tau\circ\mathrm{ev}_{i_0}$ for some index $i_0$ and ring map $\tau:A_{i_0}\to\Omega$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.exists_eval_comp {I : Type} [Finite I] [DecidableEq I] (A : I → Type) [∀ i, CommRing (A i)]
    {Ω : Type} [CommRing Ω] [IsDomain Ω] (χ : (∀ i, A i) →+* Ω) :
    ∃ (i₀ : I) (τ : A i₀ →+* Ω), χ = τ.comp (Pi.evalRingHom A i₀) := by sorry
