-- Prove2me | Theorems.hex_f0.hex_e9.Thm_Lyu2026GHZDepth_thm2_only_if
-- name    : Lyu2026GHZDepth.thm2_only_if
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-16T11:56:24.72702+00:00
-- url     : https://prove2.me/theorems/f0e9d442-1484-5003-b76d-da57fff96ad6
-- title:
--   Theorem 2, only-if half: a k-producible state solves the exponential-cone program
-- statement:
--   This is the "only if" half of Theorem 2 (single-coherence X states) of Lyu (2026).
--
--   Let $1\le k<N$ and let $\sigma$ be a $k$-producible $N$-qubit operator: $\sigma=\sum_j w_j\,|\psi_j\rangle\langle\psi_j|$ with $w_j\ge 0$, $\sum_j w_j=1$, and each $\psi_j$ a normalised product over a partition whose blocks have at most $k$ qubits. Let $\mathcal P_k$ be the set of partitions into at least two blocks of at most $k$ qubits, and for $\pi\in\mathcal P_k$ and a tilt $s_\pi=(s_{\pi,B})_{B\in\pi}$ let
--
--   $$\mu_\pi(z)=\begin{cases} e^{\,s_\pi\cdot t_\pi(z)}, & z \text{ constant on every block of } \pi,\\ 0, & \text{otherwise,}\end{cases}$$
--
--   where $t_\pi(z)_B=+1$ if $z$ is $0$ on block $B$ and $-1$ if it is $1$. Then there are weights $c_\pi\ge 0$ and tilts $s_\pi$ such that
--
--   1. $\sum_{\pi\in\mathcal P_k} c_\pi = |\sigma(0^N,1^N)|$, and
--   2. $\sum_{\pi\in\mathcal P_k} c_\pi\,\mu_\pi(z)\le \sigma(z,z)$ for every string $z\in\{0,1\}^N$.
--
--   This is the necessity direction of the exponential-cone criterion of Theorem 2; it holds for every $k$-producible operator, so the single-coherence X-state structure is not needed for it.
--
--   **Formalization Note** The population $\sigma(z,z)$ is compared through its real part. Weights and tilts are given for all partitions; only the $k$-partitions enter the sums.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Supplemental Material Sec. S4 (General criterion), Theorem 2 (restated), proof of the "only if" direction, Eqs. (S7) and (S8)

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

open Classical in
theorem thm2_only_if {N k : ℕ} (hkN : k < N) {σ : Op N} (hσ : IsKProducible k σ) :
    ∃ (c : QPartition N → ℝ) (s : QPartition N → Finset (Fin N) → ℝ),
      (∀ π, 0 ≤ c π) ∧
      ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π = ‖σ (zeroStr N) (oneStr N)‖ ∧
      ∀ z : Str N,
        ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π * muTilt π (s π) z ≤ (σ z z).re := by
  sorry

end Lyu2026GHZDepth
