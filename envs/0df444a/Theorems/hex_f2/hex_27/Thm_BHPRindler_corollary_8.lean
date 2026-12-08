-- Prove2me | Theorems.hex_f2.hex_27.Thm_BHPRindler_corollary_8
-- name    : BHPRindler.corollary_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:27.67238+00:00
-- url     : https://prove2.me/theorems/f2274f0d-fb4c-5c3f-810e-2741dcbe34eb
-- title:
--   Corollary 8 (corrected: $Q_p(N,E)\ge\min\{I(A'\rangle B),\tfrac12[I(A'\rangle B)-I(A'\rangle E)]\}$) — lower bound on the private quantum capacity
-- statement:
--   Let $(N,E)$ be a quantum wiretap channel (finite dimensions), $|\psi\rangle_{A'A}$ a pure state, $\rho=(\mathrm{id}\otimes N)(\psi)$ and $\tau=(\mathrm{id}\otimes E)(\psi)$. Then
--   $$Q_p(N,E)\ \ge\ \min\Big\{I(A'\rangle B)_\rho,\ \tfrac12\big[I(A'\rangle B)_\rho-I(A'\rangle E)_\tau\big]\Big\}.$$
--   In particular the printed bound (23), $Q_p(N,E)\ge\frac12[I(A'\rangle B)_\rho-I(A'\rangle E)_\tau]$, holds whenever $I(A'\rangle B)_\rho+I(A'\rangle E)_\tau\ge0$ (for instance for $N=\mathrm{id}$, Theorem 5).
--
--   Differences from the source:
--   - reading: Hilbert spaces of Section 2 (dimension unstated) → finite index types (finite-dimensional systems); reason: Section 2 is read for finite dimensions: the converse uses Lemma 9 (Alicki–Fannes), stated for finite-dimensional systems, and the max of Theorem 5 is attained; declared in the plan
--   - correction: Q_p(N,E) ≥ ½[I(A′⟩B)_ρ − I(A′⟩E)_τ] (23) for every pure ψ → Q_p(N,E) ≥ min{I(A′⟩B)_ρ, ½[I(A′⟩B)_ρ − I(A′⟩E)_τ]}; reason: the proof (pp. 10–11) optimizes Q < I(A′⟩B) − f, Q < I(A′⟩E_c) + f over f = (1/n) log dim F, which must be ≥ 0; the printed optimum needs I(A′⟩B) ≥ I(A′⟩E_c) = −I(A′⟩E). Counterexample to (23): N the completely dephasing qubit channel (entanglement breaking, Q(N) = 0), E a constant channel, ψ = Φ_2: right side ½[0 − (−1)] = ½ but Q_p(N,E) ≤ Q(N) = 0. See DISPROOF.md
--   - encoding: quantum channels (completely positive trace-preserving maps) → Kraus families: WildeQIT.QChannel for the given finite-dimensional channels, the countable KrausChannel for encoders and decoders; reason: Choi–Kraus theorem: the same channels
--   - encoding: capacity = supremum of achievable rates, codes with ⌊nQ⌋ qubits → sSup in EReal of the real achievable rates, ⌊nQ⌋ as Nat.floor (every rate ≤ 0 is achieved by the trivial 0-qubit code); reason: Lean convention; the set is nonempty and the value is the same; EReal avoids the junk value of a real sSup
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Corollary 8, p. 12

import Mathlib
import Definitions.hex_59.hex_a2.Def_BHPRindler_Capacities

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Corollary 8, corrected** (arXiv:1007.0997v3, p. 12). Let `(N, E)` be a quantum wiretap
channel (finite dimensions), `|ψ⟩_{A'A}` a pure state, `ρ = (id ⊗ N)(ψ)`, `τ = (id ⊗ E)(ψ)`. Then
`Q_p(N, E) ≥ min{ I(A'⟩B)_ρ, ½[I(A'⟩B)_ρ − I(A'⟩E)_τ] }`. The printed bound (23),
`Q_p(N, E) ≥ ½[I(A'⟩B)_ρ − I(A'⟩E)_τ]`, is the case `I(A'⟩B)_ρ + I(A'⟩E)_τ ≥ 0` and is false
without it (counterexample: `N` completely dephasing on a qubit, `E` constant, `ψ = Φ_2`). -/
theorem corollary_8 {a b e r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype e] [DecidableEq e] [Fintype r] [DecidableEq r]
    (N : WildeQIT.QChannel a b) (E : WildeQIT.QChannel a e) (ψ : r × a → ℂ)
    (hψ : DepolGaussian.IsUnitVec ψ) :
    ((min (cohInfo (idTensor N.apply (DepolGaussian.pureState ψ)))
        ((cohInfo (idTensor N.apply (DepolGaussian.pureState ψ)) -
          cohInfo (idTensor E.apply (DepolGaussian.pureState ψ))) / 2) : ℝ) : EReal)
      ≤ privateQuantumCapacity (qfam N) (qfam E) := by sorry

end BHPRindler
