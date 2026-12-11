-- Prove2me | Theorems.hex_ec.hex_7c.Thm_QObliqueEig_lemma_8
-- name    : QObliqueEig.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:28.057502+00:00
-- url     : https://prove2.me/theorems/ec7c25bb-b308-5394-8746-ef88cb98250c
-- title:
--   Lemma 8 — ‖Π‖ = ‖I − Π‖ for an oblique projection Π ≠ 0, I
-- statement:
--   Let $\Pi\in\mathbb C^{N\times N}$ with $\Pi^2=\Pi$, $\Pi\ne0$ and $\Pi\ne I$. Then $\|\Pi\|=\|I-\Pi\|$ in the spectral norm.
--
--   Differences from the source: none.
-- source:
--   arXiv:2609.40254v1, Lemma 8, p. 23

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Lemma 8** (Norm of an oblique projection [42]; arXiv:2609.40254v1, p. 23). If `Π² = Π`,
`Π ≠ 0` and `Π ≠ I`, then `‖Π‖ = ‖I − Π‖` (spectral norm). -/
theorem lemma_8 {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (hP : P * P = P) (h0 : P ≠ 0)
    (h1 : P ≠ 1) :
    specNorm P = specNorm (1 - P) := by sorry

end QObliqueEig
