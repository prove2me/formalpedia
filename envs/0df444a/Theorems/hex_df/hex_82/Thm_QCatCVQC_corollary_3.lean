-- Prove2me | Theorems.hex_df.hex_82.Thm_QCatCVQC_corollary_3
-- name    : QCatCVQC.corollary_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:50.318267+00:00
-- url     : https://prove2.me/theorems/df827300-0ead-5448-be19-7e2fa1e64334
-- title:
--   Corollary 3 — full-circuit simulation
-- statement:
--   For every witness $|\psi\rangle$,
--
--   $$\tilde V\big(|\psi\rangle|0\rangle^{\otimes k}|{-Y}\rangle\big)=\big(V|\psi\rangle|0\rangle^{\otimes k}\big)|{-Y}\rangle.$$
--
--   Differences from the source:
--   - encoding: gates of the complex verifier → CNOT gates have distinct control and target (CGate.Valid); reason: well-formedness of a circuit
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 72 (PDF 75), Corollary 3

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

/-- **Corollary 3 (Full-circuit simulation)** (arXiv:2602.09282v2, p. 72, PDF 75). For every witness
`|ψ⟩`, `\tilde V(|ψ⟩|0⟩^{⊗k}|−Y⟩) = (V|ψ⟩|0⟩^{⊗k})|−Y⟩`. -/
theorem corollary_3 (n k : ℕ) (gs : List (CGate (n + k))) (hgs : ∀ g ∈ gs, g.Valid) (ψ : Bits n → ℂ) :
    rcircMat (le_refl (n + k + 1)) (compileC gs) *ᵥ withAnc (padZeros n k ψ) minusY =
      withAnc (circMat (le_refl (n + k)) gs *ᵥ padZeros n k ψ) minusY := by sorry

end QCatCVQC
