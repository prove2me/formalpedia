-- Prove2me | Theorems.hex_fe.hex_a1.Thm_ThermalShadow_lemma_3
-- name    : ThermalShadow.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:20.029826+00:00
-- url     : https://prove2.me/theorems/fea11b03-19a0-59aa-9227-e6f49c90ef23
-- title:
--   Lemma 3 (corrected: ‖A‖ ≤ 1) — a $\rho_\beta$-detailed-balanced continuous-time measurement, with $\bar E^t_\varepsilon$ implementable using $\tilde O(t\beta)$ time
-- statement:
--   There are absolute constants $\Lambda_0,C>0$ and $\kappa$ with the following property. Let $\mathbb C^\iota$ be a finite-dimensional system, $a$ a block-encoding size, $\beta\ge0$ and $\Lambda\ge0$ a bound on $\|H\|$. For every Hermitian $H$ with $\|H\|\le\Lambda$ and every Hermitian $A$ with $\|A\|\le1$ there are Lindblad operators $L_1,L_2$ and a Hermitian coherent term $C$ forming a $\rho_\beta$-detailed-balanced continuous-time measurement for $A$ (Definition 2) with coefficients $(1,-1)$ and jump-rate bound $\|L_1^\dagger L_1+L_2^\dagger L_2\|\le\Lambda_0$. In particular $\operatorname{Tr}[L_1^\dagger L_1\rho_\beta]-\operatorname{Tr}[L_2^\dagger L_2\rho_\beta]=\operatorname{Tr}[A\rho_\beta]$.
--
--   Moreover, for every $t\ge0$ and $\varepsilon>0$, with $L=\log(2+t+\beta+\Lambda+1/\varepsilon)$, there is one black-box oracle circuit with a decoding of its outcomes into coarse records (or a flag for dropped events). It is fixed before $H$ and $A$, and uses
--   * at most $Ct\beta L^\kappa$ Hamiltonian-simulation time,
--   * at most $C(1+t)L^\kappa$ block-encoding uses, and
--   * at most $C(a+1)(1+t)L^\kappa$ ancilla qubits.
--
--   For every such $H$, $A$ and $a$-qubit unitary block-encoding of $A$, its instrument restricted to coarse records is within diamond-norm distance $\varepsilon$ of $\bar E^t_\varepsilon$.
--
--   Differences from the source:
--   - correction: for any self-adjoint observable A (no norm bound) → A Hermitian with ‖A‖ ≤ 1; reason: the problem setup (Section 1.2, p. 4) restricts observables to ‖A_i‖ ≤ 1, Lemma 1 and Corollary 1 assume ‖A‖ ≤ 1 and the proof (p. 12) builds L_1, L_2 from Lemma 1's A_±; without it the uniform O(1) jump-rate bound of Definition 2 fails: ⟨A⟩ = ⟨L_1†L_1⟩ − ⟨L_2†L_2⟩ ≤ ‖L_1†L_1 + L_2†L_2‖, so A = cI with c > Λ₀ has no such measurement; excluded cases: observables with ‖A‖ > 1
--   - reading: Õ(T) = O(T·Polylog(T + M + β + ‖H‖ + 1/ε + 1/δ)) and O/Θ with unspecified constants → absolute constants C, κ (and c₁, c₂) quantified before every parameter; Õ(T) read as C·T·log(2 + t + β + Λ + 1/ε)^κ; reason: the paper's Õ definition (p. 4) with a known norm bound Λ ≥ ‖H‖ in place of ‖H‖; T is polynomial in the listed parameters, so dropping it from the log changes only C and κ
--   - reading: Õ(1) block-encodings and Õ(1) ancillas, assuming an Õ(1)-ancilla block-encoding (claimed for t = Õ(1), p. 11) → C(1 + t)L^κ block-encoding uses and C(a + 1)(1 + t)L^κ ancillas for every t ≥ 0 and every a; reason: the paper's own regime is t = Õ(1) (Section 3.3, p. 11: the continuous-time measurement is applied for t = Õ(1); Corollary 1, p. 13, uses O(1) time), where C(1 + t)L^κ and C(a + 1)(1 + t)L^κ are the printed Õ(1) for a = Õ(1); for t growing faster than polylog the printed Õ(1) uses cannot hold (on a one-dimensional system the jump counts over time t distinguish A = 0 from A = t^{-1/2}·I with constant probability, while a circuit with b uses of block-encodings that differ by O(t^{-1/2}) changes its output by O(b·t^{-1/2})), so the bound grows with t
--   - generalization: a measurement for the given H → for a norm bound Λ ≥ 0 known to the circuit, a measurement for every H with ‖H‖ ≤ Λ; reason: at Λ = ‖H‖ it is the printed statement; the implementation needs a bound on ‖H‖
--   - reading: a quantum channel ε-approximating Ē^t_ε in ‖·‖⋄ → one black-box oracle circuit whose decoded instrument on the coarse records (time resolution τ = ε) is ε-close to Ē^t_ε; an extra outcome flags the events Ē^t_ε drops; reason: Ē^t_ε is subnormalized, so a trace-preserving channel can approximate it only on its records; access model of p. 4
--   - reading: ∥Σ_j L_j†L_j∥ = O(1) in Definition 2 → an absolute constant Λ₀ with ‖L_1†L_1 + L_2†L_2‖ ≤ Λ₀; reason: O(1) as a uniform constant
--   - generalization: an n-qubit system (dimension 2^n) → any finite index type ι (nonempty where the statement needs it); reason: the proof never uses the tensor-product structure; ι = {0,1}^n is the printed case
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Lemma 3, p. 12

import Mathlib
import Definitions.hex_4f.hex_1e.Def_ThermalShadow_Lindblad
import Definitions.hex_c8.hex_51.Def_ThermalShadow_OracleCircuit

/-!
# Lemma 3 — detailed-balanced continuous-time measurement from Gibbs sampling

Chen, Gilyén, arXiv:2603.16845v2, Lemma 3, p. 12.

**Constants.** There are absolute constants `Λ₀, C > 0` and `κ`.

**Parameters.** Fix a system `ℂ^ι`, a block-encoding size `a`, `β ≥ 0`, and a norm bound `Λ ≥ 0`.

**Measurement.** There are Lindblad operators `L_1, L_2` (indices `0, 1`) and a Hermitian coherent
term `C`, defined for every Hermitian `H` with `‖H‖ ≤ Λ` and every Hermitian `A` with `‖A‖ ≤ 1`.
They form a `ρ_β`-detailed-balanced continuous-time measurement for `A` (Definition 2) with
* coefficients `(1, −1)`, i.e. `Tr[L_1†L_1 ρ_β] − Tr[L_2†L_2 ρ_β] = Tr[A ρ_β]`, and
* the uniform jump-rate bound `‖L_1†L_1 + L_2†L_2‖ ≤ Λ₀` (Definition 2's `O(1)`).

**Implementation.** Let `t ≥ 0`, `ε > 0` and `L = log(2 + t + β + Λ + 1/ε)`. There is one
black-box oracle circuit, with a decoding of its outcomes into coarse records (or a flag for
events that `Ē^t_ε` drops). It is fixed before `H` and `A`. It uses
* at most `C t β L^κ` Hamiltonian-simulation time (`Õ(tβ)`),
* at most `C (1 + t) L^κ` block-encoding uses, and
* at most `C (a + 1)(1 + t) L^κ` workspace qubits.

For a block-encoding with `a = Õ(1)` ancillas and `t = Õ(1)`, the last two are the printed `Õ(1)`.
On the coarse records, the instrument it implements is within diamond distance `ε` of `Ē^t_ε`
(time resolution `τ = ε`).
-/

namespace ThermalShadow

open Matrix

/-- **Lemma 3** (arXiv:2603.16845v2, p. 12; corrected: `‖A‖ ≤ 1` added). -/
theorem lemma_3 :
    ∃ Λ₀ C : ℝ, ∃ κ : ℕ, 0 < Λ₀ ∧ 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℕ) (β Λ : ℝ), 0 ≤ β → 0 ≤ Λ →
    ∃ (L : Matrix ι ι ℂ → Matrix ι ι ℂ → Fin 2 → Matrix ι ι ℂ)
      (Cc : Matrix ι ι ℂ → Matrix ι ι ℂ → Matrix ι ι ℂ),
      (∀ H A : Matrix ι ι ℂ, H.IsHermitian → opNorm H ≤ Λ → A.IsHermitian → opNorm A ≤ 1 →
        IsCTMeasurement (gibbs β H) A (Cc H A) (L H A) ![1, -1] Λ₀) ∧
      ∀ t ε : ℝ, 0 ≤ t → 0 < ε →
        ∃ (q : ℕ) (circ : OracleCircuit ι a q)
          (dec : Qb q → Option (Fin ⌊t / ε⌋₊ → Option (Fin 2))),
          hamTime circ ≤ C * t * β * Real.log (2 + t + β + Λ + 1 / ε) ^ κ ∧
          (beUses circ : ℝ) ≤ C * (1 + t) * Real.log (2 + t + β + Λ + 1 / ε) ^ κ ∧
          (q : ℝ) ≤ C * ((a : ℝ) + 1) * (1 + t) * Real.log (2 + t + β + Λ + 1 / ε) ^ κ ∧
          ∀ (H A : Matrix ι ι ℂ) (U : Matrix (Qb a × ι) (Qb a × ι) ℂ),
            H.IsHermitian → opNorm H ≤ Λ → A.IsHermitian → opNorm A ≤ 1 →
            IsBlockEncoding U A →
            InstrClose ε (fun r σ => circInstr circ H U dec (some r) σ)
              (coarseInstr t ε (Cc H A) (L H A)) := by sorry

end ThermalShadow
