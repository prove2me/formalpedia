-- Prove2me | Theorems.hex_f0.hex_e8.Thm_FTOneShotEnt_corollary_8_3_1
-- name    : FTOneShotEnt.corollary_8_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:41.381561+00:00
-- url     : https://prove2.me/theorems/f0e830f4-897d-5ebd-84a9-57addd8ceb47
-- title:
--   Corollary 8.3.1 — localizable entanglement at finite temperature
-- statement:
--   There is a diameter bound $d_0$ such that for every $\varepsilon>0$ there are a threshold $\beta_{\rm thres}(\varepsilon)>0$ and constants $c,C,k>0$ such that the following holds for every integer $R\ge3$. Consider qubits on the vertices of the grid graph $G_{\ell_X,\ell_Y}$, with $\ell_X\le C(\log_2R)^k$ and $cR\le\ell_Y\le CR$ as in Theorem 8.2.1. There is a commuting stabilizer Hamiltonian $H=-\sum_vS_v$ such that
--
--   1. $H$ is 2D-local: every term $S_v$ is a Pauli operator supported on a region of diameter at most $d_0$ in $G_{\ell_X,\ell_Y}$;
--   2. for every inverse temperature $\beta\ge\beta_{\rm thres}(\varepsilon)$, the Gibbs state $\rho_\beta=e^{-\beta H}/\operatorname{tr}(e^{-\beta H})$ satisfies: there are qubits $Q_1,Q_2$ at distance between $cR$ and $CR$ and a Pauli correction $P(z)$ such that measuring all other qubits of $\rho_\beta$ in the computational basis, with outcome $z$, and applying $P(z)$ to $Q_1$ prepares $|\Phi\rangle_{Q_1Q_2}$ with probability at least $1-\varepsilon$:
--   $$\sum_z\big(P(z)_{Q_1}\otimes I\big)(I\otimes\langle z|)\rho_\beta(I\otimes|z\rangle)\big(P(z)_{Q_1}\otimes I\big)^\dagger\succeq(1-\varepsilon)\,|\Phi\rangle\langle\Phi| .$$
--
--   The thermal states of a 2D-local commuting Hamiltonian below a constant temperature have long-range localizable entanglement.
--
--   Differences from the source:
--   - reading: a maximally entangled state |Φ⟩ is prepared with probability at least 1 − ε (mixed ρ_β) → the averaged corrected state dominates (1 − ε)|Φ⟩⟨Φ| in the Loewner order; reason: the proof's decomposition ρ_β = E_E[E|Ψ⟩⟨Ψ|E†] gives a mixture with weight ≥ 1 − ε on |Φ⟩; it implies fidelity ≥ 1 − ε
--   - reading: (commuting) stabilizer Hamiltonian H, terms supported on constant-diameter regions → H = −Σ_v S_v with pairwise commuting Hermitian Pauli operators S_v (S_v² = I) whose Pauli supports have grid diameter ≤ d₀, d₀ fixed before ε and R; reason: constant = independent of R (the terms U Z_v U† of the proof have a light cone of the constant depth of U)
--   - reading: β_thres(ε) constant; ℓ_X, ℓ_Y as in Theorem 8.2.1; distance Θ(R) → β_thres, c, C, k depend on ε only; ℓ_X ≤ C(log₂R)^k, cR ≤ ℓ_Y ≤ CR, cR ≤ dist ≤ CR; reason: ε is fixed first
--   - reading: efficiently computable → omitted; reason: no formal content for a function on a finite set
--   - encoding: R ≥ 3 (real), z ∈ {0,1}^{ℓXℓY−2} → R ∈ ℕ; z indexed by the qubits other than Q₁, Q₂; reason: grid distances are integers
-- source:
--   arXiv:2604.05870v1, Corollary 8.3.1, p. 71

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
import Definitions.hex_40.hex_ec.Def_FTOneShotEnt_Outputs
open MeasureTheory ComplexOrder

namespace FTOneShotEnt

/-- Corollary 8.3.1 (arXiv:2604.05870v1, p. 71), localizable entanglement at finite temperature:
there is a diameter bound `d₀` such that for every `ε > 0` there are `β_thres(ε) > 0` and `c, C, k`
such that for every `R ≥ 3` there are a grid `G_{ℓX,ℓY}` (`ℓX ≤ C (log₂ R)^k`, `cR ≤ ℓY ≤ CR`)
and a commuting stabilizer Hamiltonian `H = -Σ_v S_v` whose terms are Pauli operators supported on
regions of diameter at most `d₀`, such that for every `β ≥ β_thres(ε)` there are qubits `Q₁, Q₂`
at distance `Θ(R)` and a Pauli correction `P(z)` with which measuring all other qubits of the
Gibbs state `ρ_β = e^{-βH}/tr e^{-βH}` in the computational basis and correcting `Q₁` prepares
`|Φ⟩_{Q₁Q₂}` with probability at least `1 − ε`: the averaged corrected state dominates
`(1 − ε)|Φ⟩⟨Φ|`. -/
theorem corollary_8_3_1 :
    ∃ d₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∃ βthres c C k : ℝ, 0 < βthres ∧ 0 < c ∧ 0 < C ∧ 0 < k ∧
      ∀ R : ℕ, 3 ≤ R → ∃ (ℓX ℓY : ℕ) (S : Fin ℓX × Fin ℓY → Op (Fin ℓX × Fin ℓY)),
        (ℓX : ℝ) ≤ C * Real.logb 2 R ^ k ∧ c * R ≤ ℓY ∧ (ℓY : ℝ) ≤ C * R ∧
        IsCommutingPauliTerms S ∧
        (∀ v, ∃ (P : Fin ℓX × Fin ℓY → Pauli) (s : ℂ), S v = s • pauliOp P ∧
          ∀ a ∈ pauliSupp P, ∀ b ∈ pauliSupp P, (gridGraph ℓX ℓY).dist a b ≤ d₀) ∧
        ∀ β : ℝ, βthres ≤ β → ∃ (Q₁ Q₂ : Fin ℓX × Fin ℓY) (P : (Rest Q₁ Q₂ → Fin 2) → Pauli),
          Q₁ ≠ Q₂ ∧ c * R ≤ ((gridGraph ℓX ℓY).dist Q₁ Q₂ : ℝ) ∧
          ((gridGraph ℓX ℓY).dist Q₁ Q₂ : ℝ) ≤ C * R ∧
          (measureAndCorrect Q₁ Q₂ P (gibbsState (-∑ v, S v) β) -
            ((1 - ε : ℝ) : ℂ) • bellState).PosSemidef := by sorry

end FTOneShotEnt
