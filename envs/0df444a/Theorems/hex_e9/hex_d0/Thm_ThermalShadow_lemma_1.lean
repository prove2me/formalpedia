-- Prove2me | Theorems.hex_e9.hex_d0.Thm_ThermalShadow_lemma_1
-- name    : ThermalShadow.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:25.727178+00:00
-- url     : https://prove2.me/theorems/e9d09327-28a0-5cf1-987d-51b498c59a57
-- title:
--   Lemma 1 — a $\rho_\beta$-detailed-balanced weak measurement channel with $w=\Theta(1/\log^2(2+\beta\|H\|))$, implementable with $\tilde O(\beta)$ time and $\tilde O(1)$ block-encodings
-- statement:
--   There are absolute constants $c_1,c_2,C>0$ and $\kappa$ with the following property. Let $\mathbb C^\iota$ be any finite-dimensional system, $a$ a block-encoding size, $\beta\ge0$ and $\Lambda\ge0$ a bound on $\|H\|$. Then there is a scalar $w$ with
--   $$\frac{c_1}{\log^2(2+\beta\Lambda)}\le w\le\frac{c_2}{\log^2(2+\beta\Lambda)},$$
--   and, for every Hermitian $H$ with $\|H\|\le\Lambda$ and every Hermitian $A$ with $\|A\|\le1$, Kraus operators $K_+,K_0,K_-$ such that:
--   * they form a $\rho_\beta$-detailed-balanced $w$-weak measurement channel for $A$ (Definition 1) with coefficients $(1,0,-1)$;
--   * $\|K_+^\dagger K_++K_-^\dagger K_-\|\le\tfrac2{\sqrt3}w$;
--   * $\operatorname{Tr}[\rho_\beta K_+^\dagger K_+]-\operatorname{Tr}[\rho_\beta K_-^\dagger K_-]=w\operatorname{Tr}[\rho_\beta A]$.
--
--   Moreover, for every $\varepsilon>0$, with $L=\log(2+\beta+\Lambda+1/\varepsilon)$, there is one black-box oracle circuit with a decoding of its outcomes into $\{+,0,-\}$. It is fixed before $H$ and $A$, and uses
--   * at most $C\beta L^\kappa$ Hamiltonian-simulation time,
--   * at most $CL^\kappa$ block-encoding uses, and
--   * at most $C(a+1)L^\kappa$ ancilla qubits.
--
--   For every such $H$ and every $a$-qubit unitary block-encoding of such an $A$, its instrument is within diamond-norm distance $\varepsilon$ of the full channel $E[\sigma]=\sum_iK_i\sigma K_i^\dagger\otimes|i\rangle\langle i|$.
--
--   Differences from the source:
--   - reading: Õ(T) = O(T·Polylog(T + M + β + ‖H‖ + 1/ε + 1/δ)) and O/Θ with unspecified constants → absolute constants C, κ (and c₁, c₂) quantified before every parameter; Õ(T) read as C·T·log(2 + β + Λ + 1/ε)^κ; reason: the paper's Õ definition (p. 4) with a known norm bound Λ ≥ ‖H‖ in place of ‖H‖; T is polynomial in the listed parameters, so dropping it from the log changes only C and κ
--   - generalization: w = Θ(1/log²(2 + β‖H‖)) and a channel for the given H → for a norm bound Λ ≥ 0 known to the circuit: w = Θ(1/log²(2 + βΛ)) and a channel for every H with ‖H‖ ≤ Λ; reason: at Λ = ‖H‖ it is the printed statement; w depends on β‖H‖, so the implementation needs a bound on ‖H‖ (access model, p. 4)
--   - reading: the channel can be implemented to diamond norm error ε using … → one black-box oracle circuit (fixed before H and A, knowing ι, a, β, Λ, ε) whose decoded instrument is ε-close to the full channel E with its outcome record; reason: access model of p. 4: H only through controlled e^{iHt}, A only through its block-encoding
--   - encoding: Õ(a + 1) many ancillas → the workspace size q of the circuit (the outcome register included); reason: all qubits besides the system
--   - encoding: diamond norm ‖·‖⋄ → universal bound over every reference dimension and density matrix, full trace norm, summed over outcomes; reason: the diamond norm of the difference of maps into system ⊗ classical register; no supremum junk value
--   - generalization: an n-qubit system (dimension 2^n) → any finite index type ι (nonempty where the statement needs it); reason: the proof never uses the tensor-product structure; ι = {0,1}^n is the printed case
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Lemma 1, p. 8

import Mathlib
import Definitions.hex_d7.hex_ea.Def_ThermalShadow_MeasChannel
import Definitions.hex_c8.hex_51.Def_ThermalShadow_OracleCircuit

/-!
# Lemma 1 — efficient detailed-balanced weak-measurement channels from Gibbs sampling

Chen, Gilyén, arXiv:2603.16845v2, Lemma 1, p. 8.

**Constants.** There are absolute constants `c₁, c₂, C > 0` and `κ`.

**Parameters.** Fix a system `ℂ^ι` (any finite dimension), a block-encoding size `a`,
`β ≥ 0`, and a norm bound `Λ ≥ 0`. The paper's statement is the case `Λ = ‖H‖`.

**Channel.** Then there are
* a scalar `w` with `c₁/log²(2 + βΛ) ≤ w ≤ c₂/log²(2 + βΛ)` (`w = Θ(1/log²(2 + β‖H‖))`), and
* for every Hermitian `H` with `‖H‖ ≤ Λ` and every Hermitian `A` with `‖A‖ ≤ 1`, Kraus operators
  `K₊, K₀, K₋`.

They form a `ρ_β`-detailed-balanced `w`-weak measurement channel for `A` (Definition 1) with
coefficients `(1, 0, −1)` and the bound `‖K₊†K₊ + K₋†K₋‖ ≤ (2/√3) w`. Definition 1 with these
coefficients contains the identity `Tr[ρ_β K₊†K₊] − Tr[ρ_β K₋†K₋] = w Tr[ρ_β A]`.

**Implementation.** Let `ε > 0` and `L = log(2 + β + Λ + 1/ε)`. There is one black-box oracle
circuit (with a classical decoding of its workspace outcome into `{+, 0, −}`). It is fixed before
`H` and `A`, and knows only `ι, a, β, Λ, ε`. It uses
* at most `C β L^κ` Hamiltonian-simulation time (`Õ(β)`),
* at most `C L^κ` block-encoding uses (`Õ(1)`), and
* at most `C (a + 1) L^κ` workspace qubits (`Õ(a + 1)` ancillas).

For every such `H`, and every `a`-qubit unitary block-encoding `U` of such an `A`, the instrument
it implements is within diamond distance `ε` of the full measurement channel
`E[σ] = ∑ᵢ Kᵢ σ Kᵢ† ⊗ |i⟩⟨i|`, with the outcome record kept.
-/

namespace ThermalShadow

open Matrix

/-- **Lemma 1** (arXiv:2603.16845v2, p. 8). -/
theorem lemma_1 :
    ∃ c₁ c₂ C : ℝ, ∃ κ : ℕ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℕ) (β Λ : ℝ), 0 ≤ β → 0 ≤ Λ →
    ∃ w : ℝ, c₁ / Real.log (2 + β * Λ) ^ 2 ≤ w ∧ w ≤ c₂ / Real.log (2 + β * Λ) ^ 2 ∧
    ∃ K : Matrix ι ι ℂ → Matrix ι ι ℂ → Outcome3 → Matrix ι ι ℂ,
      (∀ H A : Matrix ι ι ℂ, H.IsHermitian → opNorm H ≤ Λ → A.IsHermitian → opNorm A ≤ 1 →
        IsWeakMeasChannel (gibbs β H) A w (2 / Real.sqrt 3 * w) (K H A) lam3) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (q : ℕ) (circ : OracleCircuit ι a q) (dec : Qb q → Outcome3),
          hamTime circ ≤ C * β * Real.log (2 + β + Λ + 1 / ε) ^ κ ∧
          (beUses circ : ℝ) ≤ C * Real.log (2 + β + Λ + 1 / ε) ^ κ ∧
          (q : ℝ) ≤ C * ((a : ℝ) + 1) * Real.log (2 + β + Λ + 1 / ε) ^ κ ∧
          ∀ (H A : Matrix ι ι ℂ) (U : Matrix (Qb a × ι) (Qb a × ι) ℂ),
            H.IsHermitian → opNorm H ≤ Λ → A.IsHermitian → opNorm A ≤ 1 →
            IsBlockEncoding U A →
            InstrClose ε (circInstr circ H U dec) (fun o σ => K H A o * σ * (K H A o)ᴴ) := by sorry

end ThermalShadow
