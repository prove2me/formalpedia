-- Prove2me | Theorems.hex_e2.hex_73.Thm_NotMicrocrypt_lemma_5_7
-- name    : NotMicrocrypt.lemma_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:53.64752+00:00
-- url     : https://prove2.me/theorems/e273831c-5e06-5f01-b122-2b1d828aefc0
-- title:
--   Lemma 5.7 — $H(P_{\chi,b},P_{\chi,c})\le\||b\rangle-|c\rangle\|_2$; $H(R_{\chi,p},R_{\chi,q})\le H(p,q)$
-- statement:
--   Fix a normalized target $|\chi\rangle$, normalized reference states $|b\rangle,|c\rangle$, and a measurement on the target and reference registers. The measurement is given by operators $M_z$ with $\sum_zM_z^\dagger M_z=I$. With $P_{\chi,b}(z)=\|M_z(|\chi\rangle|b\rangle)\|^2$:
--   $$H(P_{\chi,b},P_{\chi,c})\le\||b\rangle-|c\rangle\|_2.\qquad(28)$$
--   In particular, $H(R_{\chi,p},R_{\chi,q})\le H(p,q)$ for distributions $p,q$.
--
--   Differences from the source:
--   - encoding: "a measurement on the target and reference registers" → measurement operators M_z (finite outcome set) on finite-dimensional registers with Σ M_z†M_z = I; reason: the proof chooses such operators (p. 22); every finite measurement has them
--   - generalization: states on X = {0,1}^n → states on any finite set X; reason: specializes at X = {0,1}^n; the argument uses only finiteness
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Lemma 5.7, p. 22

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Lemma 5.7**, arXiv:2609.30253v1, p. 22. Fix a target state `|χ⟩` and reference states `|b⟩, |c⟩`,
and a measurement on the target and reference registers, given by measurement operators `M_z`
with `Σ_z M_z† M_z = I`. With `P_{χ,b}(z) = ‖M_z(|χ⟩|b⟩)‖²`, `H(P_{χ,b}, P_{χ,c}) ≤ ‖|b⟩ − |c⟩‖₂` (28).
In particular, for distributions `p, q`, `H(R_{χ,p}, R_{χ,q}) ≤ H(p, q)`. -/
theorem lemma_5_7 :
    (∀ {T Rf Zo : Type} [Fintype T] [DecidableEq T] [Fintype Rf] [DecidableEq Rf] [Fintype Zo]
      (Mz : Zo → Matrix (T × Rf) (T × Rf) ℂ), ∑ z, (Mz z)ᴴ * Mz z = 1 →
      ∀ (χ : T → ℂ) (b c : Rf → ℂ), IsUnitVec χ → IsUnitVec b → IsUnitVec c →
        hell (fun z => norm2 (Mz z *ᵥ fun p => χ p.1 * b p.2) ^ 2)
          (fun z => norm2 (Mz z *ᵥ fun p => χ p.1 * c p.2) ^ 2) ≤ norm2 (b - c)) ∧
    (∀ {X : Type} [Fintype X] [DecidableEq X] (χ : X → ℂ) (p q : X → ℝ),
      IsUnitVec χ → IsDist p → IsDist q → hell (R χ p) (R χ q) ≤ hell p q) := by sorry

end NotMicrocrypt
