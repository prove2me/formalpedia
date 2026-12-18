-- Prove2me | Theorems.hex_ea.hex_ff.Thm_DepthOneCSS_tess_ccz
-- name    : DepthOneCSS.tess_ccz
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:17.564392+00:00
-- url     : https://prove2.me/theorems/eaff608d-b028-5d2f-b90f-c3dc8811a3ff
-- title:
--   Tesseract non-Clifford layer — $T^{\pm1}$ on the joining pairs implements $\overline{\mathrm{CCZ}}_{14,24,34}$
-- statement:
--   The layer applying $T(L)$ or $T(L)^\dagger$ ($T(L)=e^{-i\pi Z(L)/8}$) to each joining pair $L=\{x,x+e_4\}$ of the tesseract according as $x_1+x_2+x_3$ is even or odd preserves the tesseract code and, up to a global phase, multiplies the codeword in which logical qubit $I$ holds the bit $\lambda_I$ (basis of Eq. (2)) by $(-1)^{\lambda_{14}\lambda_{24}\lambda_{34}}$: it implements exactly $\overline{\mathrm{CCZ}}_{14,24,34}$, with no Clifford remainder.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: implements Ū up to a global phase in the fixed logical basis → ImplementsUpToPhase: U|λ̄⟩ = c ∑_μ Ū_{μλ}|μ̄⟩ with |c| = 1, |λ̄⟩ the (unnormalized) uniform superposition over the coset ∑_j λ_j x̄_j + S_X; reason: the standard CSS logical basis fixed by the logical X representatives; normalization is common to all basis states
--   - encoding: the codeword in which logical qubit I holds the bit λ_I → logicalState tesseract tessXbar λ, the coset state of ∑_I λ_I X̄_I + S_X; reason: the Z̄_I eigenstates of the symplectic basis of Eq. (2)
-- source:
--   arXiv:2610.06730v1, Tesseract non-Clifford layer (Section II, PDF 3), p. 3

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_50.hex_f7.Def_DepthOneCSS_Tesseract

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Tesseract non-Clifford layer (Sec. II, p. 3). The layer applying `T(L)` or `T(L)†` to each
joining pair `L = {x, x + e₄}` according as `x₁ + x₂ + x₃` is even or odd preserves the tesseract
code and, up to a global phase, multiplies the codeword in which logical qubit `I` holds `λ_I`
by `(-1)^{λ₁₄ λ₂₄ λ₃₄}`: it implements exactly `CCZ_{14,24,34}` in the basis of Eq. (2), with no
Clifford remainder. -/
theorem tess_ccz :
    PreservesCode tesseract tessTLayer ∧
    ImplementsUpToPhase tesseract tessXbar tessTLayer tessCCZ := by sorry

end DepthOneCSS
