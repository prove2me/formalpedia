-- Prove2me | Theorems.hex_f6.hex_f8.Thm_WeilConjectures_Etale_adjoinRoot_X_pow_sub_C_isDomain_and_regular
-- name    : WeilConjectures.Etale.adjoinRoot_X_pow_sub_C_isDomain_and_regular
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:26.35406+00:00
-- url     : https://prove2.me/theorems/f6f88f75-9a8b-55c3-99b3-d2059925000a
-- title:
--   $D[x]/(x^n-\varpi)$ is a domain, regular of dimension two at maximal ideals containing $x$
-- statement:
--   Let $D$ be a noetherian integrally closed domain, $\varpi\neq0$ with $(\varpi)$ prime and not maximal, $n>0$, and assume every prime $\mathfrak P\ni\varpi$ other than $(\varpi)$ is maximal and generated (up to elements outside $\mathfrak P$) by $\varpi$ and one element. Then $D[x]/(x^n-\varpi)$ is a domain, and its localizations at maximal ideals containing $x$ are regular of dimension $2$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 106.7 (tag 00NU), p. 254. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing

theorem WeilConjectures.Etale.adjoinRoot_X_pow_sub_C_isDomain_and_regular {D : Type} [CommRing D] [IsDomain D]
    [IsNoetherianRing D] [IsIntegrallyClosed D] (ϖ : D) (n : ℕ) (hn : 0 < n)
    (hprime : (Ideal.span {ϖ}).IsPrime) (h0 : ϖ ≠ 0) (hnmax : ¬ (Ideal.span {ϖ}).IsMaximal)
    (hgen : ∀ 𝔓 : Ideal D, 𝔓.IsPrime → ϖ ∈ 𝔓 → 𝔓 ≠ Ideal.span {ϖ} →
      𝔓.IsMaximal ∧ ∃ γ ∈ 𝔓, ∀ y ∈ 𝔓, ∃ u, u ∉ 𝔓 ∧ u * y ∈ Ideal.span {ϖ, γ})
    (f : D[X]) (hf : f = X ^ n - C ϖ) :
    IsDomain (AdjoinRoot f) ∧ ∀ (m : Ideal (AdjoinRoot f)) [m.IsMaximal],
      AdjoinRoot.root f ∈ m →
        IsRegularLocalRing (Localization.AtPrime m) ∧ ringKrullDim (Localization.AtPrime m) = 2 := by sorry
