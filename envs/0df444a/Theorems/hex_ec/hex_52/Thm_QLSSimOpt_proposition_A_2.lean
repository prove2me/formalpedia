-- Prove2me | Theorems.hex_ec.hex_52.Thm_QLSSimOpt_proposition_A_2
-- name    : QLSSimOpt.proposition_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:07.560593+00:00
-- url     : https://prove2.me/theorems/ec52d0ad-8689-53d1-a3be-c9f7f2866da3
-- title:
--   Proposition A.2 — a real compiled circuit ImplementTransducer(S; κ, ŝ) with error < 10⁻³, O(κ) U_H calls, O(κ/s) R_e calls, O(log κ) clock qubits
-- statement:
--   There is an absolute constant $C>0$ such that for every $\kappa\ge2$ and $\hat s>0$ there is one compiled circuit $U_{\rm fin}=$ `ImplementTransducer(S; κ, ŝ)` of the real compilation class (controlled $S^\circ$, controlled $U_H$ and $R_e$ parts of $\mathcal O$, real label-conditioned two-qubit clock and control gates on the clock and ancilla register $TE$), chosen before the instance and hence independent of the catalyst, with $t_T+t_E\le C\log\kappa$ clock and ancilla qubits, at most $C\kappa$ controlled applications of $S^\circ$, at most $C\kappa$ real clock and control gates and at most $C\kappa$ controlled $U_H$ calls, such that for every input of the upper-bound normalization with $3s/8\le\hat s\le5s/2$ and every Hermitian unitary $U_H$ with signal-zero block $H/\alpha_H$: it makes at most $C\kappa/s$ controlled $R_e$ calls, $\|U_{\rm fin}(|0\rangle_A|e\rangle_{GD})-|0\rangle_A|\psi\rangle_{GD}\|<10^{-3}$ for the ideal output $\psi$ of (26) (60), and it returns the ancilla register $E$ to $|0\rangle$.
--
--   Differences from the source:
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - reading: "a circuit ImplementTransducer(S; κ, ŝ), independent of the catalyst … all clock and control gates are real" → one member of the compiled class `CompCircuit` (controlled S°, controlled oracle-layer parts, real orthogonal label-conditioned two-qubit TE gates), chosen from κ, ŝ before the instance; reason: the structure described on pp. 11, 20 and in Lemma A.1; the budgets (59) are construction parameters, not part of the conclusion
--   - reading: "O(κ(a + 1)) extra gates in addition to those queries" → ≤ Cκ controlled applications of S° and ≤ Cκ real clock/control gates; each controlled S° costs ≤ C(b_q + 1) = O(a + 1) gates by Proposition 4.8; reason: the compiled class treats the controlled S° circuit as one step; the gate count is the product of Proposition 4.8's per-call cost and the number of calls, as in the proof (p. 33)
--   - reading: "O(κ/s) controlled queries to R_e" → the fixed circuit has at most Cκ/s controlled R_e calls for every admissible input; reason: the circuit is fixed from κ, ŝ; on the promise 1 + κ/ŝ = O(κ/s) (p. 33)
--   - encoding: "all ancilla qubits return to |0⟩" → `ReturnsAncilla`: the circuit maps every vector with the ancilla register E at |0⟩ to such a vector; reason: for a unitary this is exact return of the ancillas
--   - generalization: U_H of Proposition 4.3 → every Hermitian unitary U_H with signal-zero block H/α_H; reason: the error bound uses only the transducer identity of Proposition 4.8, which holds for every such U_H
--   - encoding: C^d, H_GD, finite-dimensional Hilbert spaces → vectors and matrices indexed by an arbitrary finite type (`EuclideanSpace ℂ ι`, `Matrix ι ι ℂ`); reason: every finite-dimensional space is such a space and every such type is one; same instances
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Proposition A.2, p. 33

import Mathlib
import Definitions.hex_45.hex_a0.Def_QLSSimOpt_Compile

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Proposition A.2 (finite preparation circuit), arXiv:2609.33686v1, p. 33. There is an absolute `C`
such that for all `κ ≥ 2` and `ŝ > 0` there is one real compiled circuit `ImplementTransducer(S; κ, ŝ)`
(fixed before the instance, hence independent of the catalyst), with `t = t_T + t_E ≤ C log κ` clock
and ancilla qubits, at most `Cκ` controlled applications of `S°`, at most `Cκ` real clock and control
gates and at most `Cκ` controlled `U_H` calls, such that for every input of the upper-bound
normalization with `3s/8 ≤ ŝ ≤ 5s/2` and every Hermitian unitary `U_H` block-encoding `H/α_H`: it
makes at most `Cκ/s` controlled `R_e` calls,
`‖ImplementTransducer(|0⟩_A|e⟩_GD) − |0⟩_A|ψ⟩_GD‖ < 10⁻³` (60) for the ideal output `ψ` of (26), and
it returns the ancilla register `E` to `|0⟩`. -/
theorem proposition_A_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ κ ŝ : ℝ, 2 ≤ κ → 0 < ŝ →
      ∃ (tT tE : ℕ) (U : CompCircuit (tT + tE)),
        ((tT + tE : ℕ) : ℝ) ≤ C * Real.log κ ∧ (U.numWork : ℝ) ≤ C * κ ∧
        (U.numTEGates : ℝ) ≤ C * κ ∧ (U.numUH : ℝ) ≤ C * κ ∧
        ∀ {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
          (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (b₀ : β)
          (UH : Matrix (β × (Fin 4 × ι)) (β × (Fin 4 × ι)) ℂ),
          A.IsHermitian → IsUnit A → specNorm A ≤ 1 → specNorm A⁻¹ ≤ κ → ‖b‖ = 1 →
          3 * ‖act A⁻¹ b‖ / 8 ≤ ŝ → ŝ ≤ 5 * ‖act A⁻¹ b‖ / 2 →
          IsHermBlockUnitary b₀ UH ((((alphaH κ)⁻¹ : ℝ) : ℂ) • auxH κ A) →
            (U.numRe : ℝ) ≤ C * κ / ‖act A⁻¹ b‖ ∧
            ‖act (U.mat (prepWorkSB κ ŝ b₀) UH (reflAbout (inputE b)))
                  (zeroA (tT + tE) b₀ (inputE b)) -
                zeroA (tT + tE) b₀
                  (prepPsi (rParam κ ŝ) (twoReflU (reflAbout (inputE b)) (kerP κ A)) (inputE b))‖
              < 1 / 1000 ∧
            ReturnsAncilla tT tE (U.mat (prepWorkSB κ ŝ b₀) UH (reflAbout (inputE b))) := by sorry

end QLSSimOpt
