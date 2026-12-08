-- Prove2me | Theorems.hex_f2.hex_58.Thm_HarrowNielsenRobust_cnot_robustness
-- name    : HarrowNielsenRobust.cnot_robustness
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:12.140275+00:00
-- url     : https://prove2.me/theorems/f2580652-0f61-534f-9d7f-e673d8252ca6
-- title:
--   $R_g(\mathrm{cnot})=R_s(\mathrm{cnot})=1$ and the noise of Eq. (79) (corrected: $I$ and $X$ interchanged in Eq. (79)) (p. 12)
-- statement:
--   $R_g(\mathrm{cnot})=R_s(\mathrm{cnot})=1$. The operation $\mathcal F(\rho)=(|0\rangle\langle0|\otimes X)\rho(|0\rangle\langle0|\otimes X)+(|1\rangle\langle1|\otimes I)\rho(|1\rangle\langle1|\otimes I)$ — measure the first qubit, then conditionally apply $X$ or $I$ to the second, a classical (anti-)controlled not implementable by local operations and classical communication — is a trace-preserving quantum operation, is separable, and $\mathrm{cnot}+\mathcal F$ is a separable quantum operation.
--
--   Differences from the source:
--   - correction: F(ρ) = (|0⟩⟨0|⊗I)ρ(|0⟩⟨0|⊗I) + (|1⟩⟨1|⊗X)ρ(|1⟩⟨1|⊗X) (Eq. (79)) with cnot + F separable → F(ρ) = (|0⟩⟨0|⊗X)ρ(|0⟩⟨0|⊗X) + (|1⟩⟨1|⊗I)ρ(|1⟩⟨1|⊗I) (noise79); reason: as printed cnot + tF is entangled for every t ≥ 0: ρ(cnot + tF) is supported on span{vec(|0⟩⟨0|⊗I), vec(|1⟩⟨1|⊗X)} with Gram matrix [[1+t, 1],[1, 1+t]] (not diagonal) while the only product vectors there are the two basis vectors (partial-transpose eigenvalue −1/2 for t = 1, 3); Eq. (78) (k ≠ l) applied to √2|0⟩⟨0|⊗I/√2 + √2|1⟩⟨1|⊗X/√2 gives exactly |0⟩⟨0|⊗X and |1⟩⟨1|⊗I, and then cnot + F is separable (average of |v_θ⟩⟨v_θ|, v_θ = vec(diag(1, e^{iθ}) ⊗ (I + e^{−iθ}X)))
--   - encoding: "F can be implemented via LOCC by measuring the first qubit …" → F is defined by its two Kraus operators |0⟩⟨0|⊗X, |1⟩⟨1|⊗I; reason: that Kraus form is the measure-and-correct protocol; no LOCC class is defined
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, R_g(cnot) = R_s(cnot) = 1 and the noise of Eq. (79) (p. 12), p. 12

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- arXiv:quant-ph/0301108v1, p. 12 (Eq. (79) corrected: `I` and `X` interchanged).
`R_g(cnot) = R_s(cnot) = 1`; the operation
`F(ρ) = (|0⟩⟨0| ⊗ X) ρ (|0⟩⟨0| ⊗ X) + (|1⟩⟨1| ⊗ I) ρ (|1⟩⟨1| ⊗ I)` (measure the first qubit, then
conditionally apply `X` or `I` to the second) is trace-preserving, completely positive and
separable, and `cnot + F` is a separable quantum operation. -/
theorem cnot_robustness :
    globalRob (adU cnot) = 1 ∧ sepRob (adU cnot) = 1 ∧
    IsChannel noise79 ∧ IsSeparableOp noise79 ∧ IsSeparableOp (adU cnot + noise79) := by sorry

end HarrowNielsenRobust
