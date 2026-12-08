-- Prove2me | Theorems.hex_e5.hex_37.Thm_BHPRindler_theorem_7
-- name    : BHPRindler.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:28.127264+00:00
-- url     : https://prove2.me/theorems/e537c0f2-c247-5354-95e7-0883715d66e7
-- title:
--   Theorem 7 — one encoding achieves entanglement transmission over several channels at every rate below $\min_j I(A'\rangle B_j)$
-- statement:
--   Let $|\psi\rangle_{A'A}$ be a pure state, $N_j$ a quantum channel from $A$ to $B_j$ for $j=1,\dots,m$ (finite dimensions) and $\rho_j=(\mathrm{id}_{A'}\otimes N_j)(\psi)$. Every rate $R<\min_jI(A'\rangle B_j)_{\rho_j}$ is achievable for entanglement transmission over all $N_j$ simultaneously with a single encoding: for every $\delta>0$ and all large $n$ there is one encoder $A$ of $\lfloor nR\rfloor$ qubits into $A^{\otimes n}$ and, for each $j$, a decoder $B_j$ with $\|(\mathrm{id}\otimes B_j\circ N_j^{\otimes n}\circ A)(\Phi_{2^{\lfloor nR\rfloor}})-\Phi_{2^{\lfloor nR\rfloor}}\|_1\le\delta$.
--
--   Differences from the source:
--   - reading: Hilbert spaces of Section 2 (dimension unstated) → finite index types (finite-dimensional systems); reason: Section 2 is read for finite dimensions: the converse uses Lemma 9 (Alicki–Fannes), stated for finite-dimensional systems, and the max of Theorem 5 is attained; declared in the plan
--   - reading: there is a single encoding achieving entanglement transmission for all j at the rate min_j I(A′⟩B_j) → every rate R with R < I(A′⟩B_j) for all j is simultaneously achievable (one encoder, decoders depending on j); reason: the sense in which Theorem 2 (Lloyd–Shor–Devetak) gives rates: achievability exactly at the minimum with ⌊nQ⌋ qubits and fixed δ can fail by a second-order term; equivalently the simultaneous capacity is at least the minimum
--   - encoding: 1 ≤ j ≤ k → j : Fin m and the hypothesis ∀ j, R < I(A′⟩B_j) instead of R < min_j; reason: for m ≥ 1 the same; for m = 0 the statement is trivially true
--   - encoding: quantum channels (completely positive trace-preserving maps) → Kraus families: WildeQIT.QChannel for the given finite-dimensional channels, the countable KrausChannel for encoders and decoders; reason: Choi–Kraus theorem: the same channels
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Theorem 7, p. 10

import Mathlib
import Definitions.hex_59.hex_a2.Def_BHPRindler_Capacities

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Theorem 7** (arXiv:1007.0997v3, p. 10). Let `|ψ⟩_{A'A}` be a pure state, `N_j` a quantum
channel from `A` to `B_j` (`j = 1, …, m`, finite dimensions) and `ρ_j = (id_{A'} ⊗ N_j)(ψ)`.
A single encoding achieves entanglement transmission for all `j` at the rate
`min_j I(A'⟩B_j)_{ρ_j}` (6): every rate `R` below every `I(A'⟩B_j)_{ρ_j}` is achievable
simultaneously over `N_1, …, N_m` with one encoder (the decoders may depend on `j`). -/
theorem theorem_7 {a r : Type} [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]
    {m : ℕ} {b : Fin m → Type} [∀ j, Fintype (b j)] [∀ j, DecidableEq (b j)]
    (N : (j : Fin m) → WildeQIT.QChannel a (b j)) (ψ : r × a → ℂ)
    (hψ : DepolGaussian.IsUnitVec ψ) (R : ℝ)
    (hR : ∀ j : Fin m, R < cohInfo (idTensor (N j).apply (DepolGaussian.pureState ψ))) :
    IsSimultaneouslyAchievable (fun j => qfam (N j)) R := by sorry

end BHPRindler
