-- Prove2me | Theorems.hex_f9.hex_ed.Thm_XiaoAffineDiag_lemma_2
-- name    : XiaoAffineDiag.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:53.19799+00:00
-- url     : https://prove2.me/theorems/f9ed3607-a12f-502d-aecd-018d7bbbad4f
-- title:
--   Lemma 2 — commutators of propagated errors lie in $\mathcal D^{(\ell-2)}_n$; for $\ell=3$, Clifford errors with $Z$-type commutators
-- statement:
--   For every $\ell\ge2$ and all $E_1,E_2\in\mathcal{XD}^{(\ell-1)}_n$, in particular any two propagated Pauli errors of a level-$\ell$ affine–diagonal circuit, $[E_1,E_2]=E_1E_2E_1^{-1}E_2^{-1}\in\mathcal D^{(\ell-2)}_n$, with $\mathcal D^{(0)}_n$ the global phases. For $\ell=3$: the elements of $\mathcal{XD}^{(2)}_n$ are Clifford ($\mathcal{XD}^{(2)}_n\subseteq\mathcal C^{(2)}_n$), and $\mathcal D^{(1)}_n$ consists exactly of the operators $e^{i\phi}Z(z)$. So the pairwise commutators are $Z$-type Pauli operators up to a phase.
--
--   Differences from the source:
--   - reading: no range for $\ell$ is printed → $\ell\ge2$; reason: Lemma 2 refers to the propagated errors of Lemma 1, which assumes $\ell\ge2$, and $\mathcal D^{(\ell-2)}$ needs $\ell-2\ge0$
--   - reading: $\mathcal D^{(0)}_n=\{I_n\}$ (Section S1.3) versus $\{e^{i\phi}I_n\}$ (Proposition 5) → $\mathcal D^{(0)}_n$ is the group of global phases; reason: with $\{I_n\}$ the lemma fails at $\ell=2$: $[Z,X]=-I$; Proposition 5 states the global-phase convention
--   - generalization: two propagated Pauli errors → any $E_1,E_2\in\mathcal{XD}^{(\ell-1)}_n$; reason: the paper's proof (S19) covers all of $\mathcal{XD}^{(\ell-1)}_n$, which contains every propagated error by Lemma 1
--   - encoding: pairwise commutators are $Z$-type Pauli operators in $\mathcal D^{(1)}_n$ → the commutator clause at $\ell=3$ together with $\mathcal D^{(1)}_n=\{e^{i\phi}Z(z)\}$; reason: the second clause characterizes $\mathcal D^{(1)}_n$ as the $Z$-type Paulis with a phase
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Lemma 2, p. 2, Eq. (3)

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup

open Matrix

namespace XiaoAffineDiag

/-- **Lemma 2** (Commutators of propagated errors; arXiv:2610.03605v1, p. 2, Eq. (3)). Let
`ℓ ≥ 2`. For any `E₁, E₂ ∈ XD(ℓ−1)_n` (in particular two propagated Pauli errors of a level-`ℓ`
affine–diagonal circuit), `[E₁, E₂] = E₁ E₂ E₁⁻¹ E₂⁻¹ ∈ D(ℓ−2)_n` (`D(0)_n` = global phases). For
`ℓ = 3`: the elements of `XD(2)_n` are Clifford (`XD(2)_n ⊆ C(2)_n`), and `D(1)_n` consists exactly of
the Z-type Pauli strings `Z(z)` times a global phase, so the pairwise commutators are Z-type Pauli
operators. -/
theorem lemma_2 (n : ℕ) :
    (∀ ℓ : ℕ, 2 ≤ ℓ → ∀ E₁ ∈ xdLevel n (ℓ - 1), ∀ E₂ ∈ xdLevel n (ℓ - 1),
      E₁ * E₂ * E₁⁻¹ * E₂⁻¹ ∈ diagLevel n (ℓ - 2)) ∧
    xdLevel n 2 ⊆ cliffordLevel n 2 ∧
    (∀ U : UG n, U ∈ diagLevel n 1 ↔
      ∃ (ϕ : ℝ) (z : Bits n), (U : Op n) = Complex.exp (ϕ * Complex.I) • zMat z) := by sorry

end XiaoAffineDiag
