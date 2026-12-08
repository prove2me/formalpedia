-- Prove2me | Theorems.hex_e5.hex_63.Thm_LatticeTrotter_gate_complexity
-- name    : LatticeTrotter.gate_complexity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:31.657375+00:00
-- url     : https://prove2.me/theorems/e563a670-5895-5f04-83c5-032560c21b36
-- title:
--   Gate complexity: $r_1=O(nt^2/\epsilon)$, $r_{2k}=O(t(nt/\epsilon)^{1/2k})$ segments; $O((nt)^2)$, $O((nt)^{1+1/2k})$ and $(nt)^{1+o(1)}$ gates
-- statement:
--   For normalized $n$-qubit lattice Hamiltonians $H$ (as in Eq. (3)), with constants independent of $n$, $H$ and $t$:
--   (a) there is $C$ such that for all $t\ge0$ and $\epsilon>0$, with $r_1=\max(1,\lceil Cnt^2/\epsilon\rceil)$ segments, $\|\mathscr S_1(t/r_1)^{r_1}-e^{-itH}\|\le\epsilon$;
--   (b) for every $k\ge1$ there is $C_k$ such that for all $t\ge0$ and $\epsilon>0$, with $r_{2k}=\max(1,\lceil C_kt(nt/\epsilon)^{1/(2k)}\rceil)$, $\|\mathscr S_{2k}(t/r_{2k})^{r_{2k}}-e^{-itH}\|\le\epsilon$;
--   (c) at constant accuracy $\epsilon>0$: there is $C$ such that for all $n$, $H$ and $t\ge1$ some $r\ge1$ gives a circuit of two-qubit gates $e^{-i\theta H_{j,j+1}}$ implementing $\mathscr S_1(t/r)^r$ (written out from Eq. (1)) that approximates $e^{-itH}$ to within $\epsilon$ with at most $C(nt)^2$ gates; and for every $k\ge1$ there is $C_k$ with the same for $\mathscr S_{2k}(t/r)^r$ (written out from Eq. (2)) and at most $C_k(nt)^{1+1/(2k)}$ gates;
--   (d) for every $\epsilon>0$ and $\delta>0$ there are $k\ge1$ and $C$ such that for all $n$, $H$ and $t\ge1$ the circuit for some $\mathscr S_{2k}(t/r)^r$ approximates $e^{-itH}$ to within $\epsilon$ with at most $C(nt)^{1+\delta}$ gates; that is, product formulas simulate lattice Hamiltonians with $(nt)^{1+o(1)}$ gates.
--
--   Differences from the source:
--   - encoding: n-qubit lattice Hamiltonian H = Σ_{j=1}^{n−1} H_{j,j+1}, each H_{j,j+1} Hermitian, acting nontrivially only on qubits j, j+1, max_j ‖H_{j,j+1}‖ ≤ 1 → LatticeHam n with two-qubit terms h_j (4×4 matrices), H_{j,j+1} = embed n h_j j = I_{2^{j−1}} ⊗ h_j ⊗ I_{2^{n−j−1}} on the basis Fin n → Fin 2 (paper qubit q = coordinate q−1); IsNormalized: h_j Hermitian and ‖h_j‖ ≤ 1 for 1 ≤ j ≤ n−1; reason: an operator acting nontrivially only on qubits j, j+1 is exactly I ⊗ h ⊗ I for a two-qubit h, and ‖I ⊗ h ⊗ I‖ = ‖h‖
--   - generalization: H_odd = Σ_{k=1}^{n/2} H_{2k−1,2k}, H_even = Σ_{k=1}^{n/2−1} H_{2k,2k+1} (limits presuppose even n) → H_odd = Σ_{j odd, 1 ≤ j ≤ n−1} H_{j,j+1}, H_even = Σ_{j even, 1 ≤ j ≤ n−1} H_{j,j+1}, for every n ∈ ℕ (n ≤ 1: no bonds, H = 0); reason: for even n the sums are the paper's; odd n (and the trivial n ≤ 1) are added cases, so the statement specializes to the source
--   - reading: "it suffices to choose r₁ = O(nt²/ϵ)", "r_{2k} = O(t(nt/ϵ)^{1/2k})" → r₁ = max(1, ⌈Cnt²/ε⌉), r_{2k} = max(1, ⌈C_k t(nt/ε)^{1/(2k)}⌉) with C, C_k independent of n, H, t, ε, for all t ≥ 0, ε > 0; reason: a segment count is a positive integer; O(·) with constants uniform in n, H, t and ε
--   - reading: gate complexity O((nt)²), O((nt)^{1+1/2k}) "assuming that we simulate with constant accuracy", and (nt)^{1+o(1)} → gate count = number of two-qubit gates e^{−iθH_{j,j+1}} of the circuit S(t/r)^r written out from Eqs. (1)-(2) without merging (repeatCircuit, gateCount); ∀ ε > 0 ∃ C (constants may depend on ε, k, δ), for all n, H and t ≥ 1; (nt)^{1+o(1)} as ∀ δ > 0 ∃ k ∃ C with ≤ C(nt)^{1+δ} gates; reason: each such gate is a two-qubit unitary, i.e. O(1) elementary gates; the bounds in powers of nt need t bounded below (for t → 0 at fixed n ≥ 2 the circuit still has a gate), and t ≥ 1 is the asymptotic regime of the claim; the δ-form is the paper's own argument (p. 2)
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Gate complexity (Main result, p. 2), p. 2

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas
import Definitions.hex_8b.hex_46.Def_LatticeTrotter_Lattice

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Gate complexity (Main result, arXiv:1901.00564v2, p. 2). For normalized `n`-qubit lattice
Hamiltonians, with constants independent of `n`, `H` and `t`:
(a) `r₁ = max(1, ⌈Cnt²/ε⌉)` segments of `S₁` reach accuracy `ε`;
(b) for each `k ≥ 1`, `r_{2k} = max(1, ⌈C_k t(nt/ε)^{1/(2k)}⌉)` segments of `S_{2k}` reach `ε`;
(c) at constant accuracy `ε`, for `t ≥ 1` the circuits of two-qubit gates `e^{−iθH_{j,j+1}}`
implementing `S₁(t/r)^r` and `S_{2k}(t/r)^r` reach accuracy `ε` with `O((nt)²)` and
`O((nt)^{1+1/(2k)})` gates;
(d) for every `δ > 0` some `k` gives `O((nt)^{1+δ})` gates, i.e. gate complexity `(nt)^{1+o(1)}`. -/
theorem gate_complexity :
    (∃ C : ℝ, ∀ (n : ℕ) (L : LatticeHam n), L.IsNormalized → ∀ t ε : ℝ, 0 ≤ t → 0 < ε →
      ‖(S1 L.Hodd L.Heven (t / (max 1 ⌈C * n * t ^ 2 / ε⌉₊ : ℕ))) ^ (max 1 ⌈C * n * t ^ 2 / ε⌉₊)
          - U L.H t‖ ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ (n : ℕ) (L : LatticeHam n), L.IsNormalized →
      ∀ t ε : ℝ, 0 ≤ t → 0 < ε →
      ‖(S2k L.Hodd L.Heven k
            (t / (max 1 ⌈C * t * (n * t / ε) ^ ((1 : ℝ) / (2 * k))⌉₊ : ℕ))) ^
          (max 1 ⌈C * t * (n * t / ε) ^ ((1 : ℝ) / (2 * k))⌉₊) - U L.H t‖ ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (n : ℕ) (L : LatticeHam n), L.IsNormalized →
      ∀ t : ℝ, 1 ≤ t → ∃ r : ℕ, 1 ≤ r ∧
        ‖L.evalCircuit (repeatCircuit (circS1 n (t / r)) r) - U L.H t‖ ≤ ε ∧
        (gateCount (repeatCircuit (circS1 n (t / r)) r) : ℝ) ≤ C * ((n : ℝ) * t) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ (n : ℕ) (L : LatticeHam n), L.IsNormalized →
      ∀ t : ℝ, 1 ≤ t → ∃ r : ℕ, 1 ≤ r ∧
        ‖L.evalCircuit (repeatCircuit (circS2k n k (t / r)) r) - U L.H t‖ ≤ ε ∧
        (gateCount (repeatCircuit (circS2k n k (t / r)) r) : ℝ) ≤
          C * ((n : ℝ) * t) ^ (1 + (1 : ℝ) / (2 * k))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ,
      ∀ (n : ℕ) (L : LatticeHam n), L.IsNormalized → ∀ t : ℝ, 1 ≤ t → ∃ r : ℕ, 1 ≤ r ∧
        ‖L.evalCircuit (repeatCircuit (circS2k n k (t / r)) r) - U L.H t‖ ≤ ε ∧
        (gateCount (repeatCircuit (circS2k n k (t / r)) r) : ℝ) ≤ C * ((n : ℝ) * t) ^ (1 + δ)) := by sorry

end LatticeTrotter
