-- Prove2me | Theorems.hex_e0.hex_40.Thm_RenyiCMI_eqs_8_13_to_8_15
-- name    : RenyiCMI.eqs_8_13_to_8_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:52:02.897692+00:00
-- url     : https://prove2.me/theorems/e040059f-ec74-5799-985a-99067050cb8b
-- title:
--   Section 8.3, Eqs. (8.13)-(8.15): $I_0\le I_2$, $I_{\min}\le I_{\max}$, $I_{\min}\le I_2$ (all $\cdot_{\rho|\rho}$) for positive definite $\rho_{ABC}$
-- statement:
--   For every positive definite state $\rho_{ABC}$:
--   $$I_0(A;B|C)_{\rho|\rho}\le I_2(A;B|C)_{\rho|\rho},\quad I_{\min}(A;B|C)_{\rho|\rho}\le I_{\max}(A;B|C)_{\rho|\rho},\quad I_{\min}(A;B|C)_{\rho|\rho}\le I_2(A;B|C)_{\rho|\rho},$$
--   with $I_\alpha(A;B|C)_{\rho|\rho}=\Delta_\alpha(\rho,\rho_{AC},\rho_C,\rho_{BC})$ (8.8), $I_{\max}=\Delta_{\max}(\rho,\rho_{AC},\rho_C,\rho_{BC})$ (6.56), $I_{\min}=\tilde\Delta_{1/2}(\rho,\rho_{AC},\rho_C,\rho_{BC})$ (6.57).
--
--   Differences from the source:
--   - encoding: I_0|ρ by (8.10), I_2|ρ by (8.11) → renyiCMIrho ρ 0 and renyiCMIrho ρ 2, i.e. (8.8) at α = 0, 2; reason: (8.10), (8.11) are (8.8) at α = 0, 2 (ρ^0 = I for positive definite ρ)
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: S(H)++ → Matrix.PosDef together with WildeQIT.IsDensityOperator; reason: the same set (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
--   - encoding: Δ_max by (6.41) = (6.42) → deltaMax by the operator-inequality form (6.42): EReal sInf of {λ : e^λ K − ρ ⪰ 0}; reason: (6.41) = (6.42) for positive definite arguments, as printed
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Section 8.3, Eqs. (8.13)-(8.15), p. 31 (PDF 31)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Section 8.3, Eqs. (8.13)-(8.15)** (arXiv:1403.6102v6, p. 31). For positive definite `ρ_ABC`:
`I_0(A;B|C)_{ρ|ρ} ≤ I_2(A;B|C)_{ρ|ρ}`, `I_min(A;B|C)_{ρ|ρ} ≤ I_max(A;B|C)_{ρ|ρ}`, and
`I_min(A;B|C)_{ρ|ρ} ≤ I_2(A;B|C)_{ρ|ρ}`. -/
theorem eqs_8_13_to_8_15 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hpd : ρ.PosDef) :
    renyiCMIrho ρ 0 ≤ renyiCMIrho ρ 2 ∧ Imin ρ ≤ Imax ρ ∧ Imin ρ ≤ renyiCMIrho ρ 2 := by sorry

end RenyiCMI
