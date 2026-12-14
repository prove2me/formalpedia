-- Prove2me | Theorems.hex_ec.hex_cd.Thm_NotMicrocrypt_lemma_5_8
-- name    : NotMicrocrypt.lemma_5_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:53.463043+00:00
-- url     : https://prove2.me/theorems/eccd3811-581a-500e-9b3a-2de2c4bf976c
-- title:
--   Lemma 5.8 — $H^2(R_{\psi,p},R_{\phi,r})\ge(1-|\langle\phi|\psi\rangle|^2)/4$
-- statement:
--   Let $|\psi\rangle,|\phi\rangle$ be normalized states on a finite set $X$ with basis distributions $p,r$. Then
--   $$H^2(R_{\psi,p},R_{\phi,r})\ge\frac{1-|\langle\phi|\psi\rangle|^2}4.\qquad(30)$$
--   Here $\langle\phi|\psi\rangle=\sum\overline{\phi(x)}\psi(x)$.
--
--   Differences from the source:
--   - generalization: states on X = {0,1}^n → states on any finite set X; reason: specializes at X = {0,1}^n; the argument uses only finiteness
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Lemma 5.8, p. 22

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Lemma 5.8**, arXiv:2609.30253v1, p. 22. Let `|ψ⟩, |ϕ⟩` be normalized states on a finite set `X`,
with basis distributions `p, r`. Then `H²(R_{ψ,p}, R_{ϕ,r}) ≥ (1 − |⟨ϕ|ψ⟩|²)/4` (30). -/
theorem lemma_5_8 {X : Type} [Fintype X] [DecidableEq X] (ψ ϕ : X → ℂ)
    (hψ : IsUnitVec ψ) (hϕ : IsUnitVec ϕ) :
    hell (R ψ (basisDist ψ)) (R ϕ (basisDist ϕ)) ^ 2 ≥ (1 - ‖inner ϕ ψ‖ ^ 2) / 4 := by sorry

end NotMicrocrypt
