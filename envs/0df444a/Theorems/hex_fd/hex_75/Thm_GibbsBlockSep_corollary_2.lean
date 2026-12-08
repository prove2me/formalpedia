-- Prove2me | Theorems.hex_fd.hex_75.Thm_GibbsBlockSep_corollary_2
-- name    : GibbsBlockSep.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:43.947359+00:00
-- url     : https://prove2.me/theorems/fd759869-7564-5c5e-b767-4802a3a387e6
-- title:
--   Corollary 2 — the Gibbs state has entanglement depth and entanglement width at most $C_\beta$
-- statement:
--   For every geometrically $r$-local ring Hamiltonian and every $0\le\beta<\infty$, the Gibbs state $g_\beta$ satisfies:
--
--   **(i)** Its entanglement depth is at most $C_\beta$. That is, $g_\beta$ is a finite convex mixture of block-product states $\bigotimes_A\sigma_A$ (density matrices on the blocks of a partition of the ring) in which every block has at most $k$ qubits, for some natural number $k\le C_\beta$.
--
--   **(ii)** Its entanglement width is at most $C_\beta$. That is, $g_\beta$ is such a mixture in which every block lies in a cyclic interval of $k$ consecutive sites, for some natural $k\le C_\beta$.
--
--   Here $C_\beta=\exp(\exp(e^{16r}\max(1,\beta)))$.
--
--   Differences from the source:
--   - reading: H = Σ_j h_j is a Hamiltonian with local terms h_j (Hermiticity of the individual terms is not stated) → every local term h_j is Hermitian (RingHam.hermitian); reason: the local terms of a Hamiltonian are physical interactions; the restrictions H_Λ, H\k, H_{Λ\b} that the paper exponentiates and orders in the Loewner sense are only Hamiltonians when the terms are Hermitian
--   - encoding: "entanglement depth (width) bounded by C_β", the depth being the smallest k such that the state is a mixture of block-product states on k qubits → ∃ k : ℕ, k ≤ C_β ∧ DepthLE g_β k (resp. WidthLE g_β k); reason: producibility with blocks of at most k qubits (extent at most k) is monotone in k, so the least such k is ≤ C_β iff some k ≤ C_β works; avoids a natural-number infimum of a possibly empty set
--   - reading: "mixture of block-product states on k qubits"; width: "k bounds the spatial extent of the blocks" → blocks are arbitrary site sets with density-matrix factors; the extent of a block is the length of the shortest cyclic interval containing it; reason: the standard definitions of Refs. [13, 58, 59] on the ring
--   - encoding: sites 1, …, N of a ring, labels modulo N → Fin N with label z ↦ index (z − 1) mod N (siteOf); cyclic intervals cyc N a b; reason: Lean convention; the same sites and intervals
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Corollary 2, p. 2

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_15.hex_19.Def_GibbsBlockSep_Hamiltonian
import Definitions.hex_62.hex_a0.Def_GibbsBlockSep_BlockMixture

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Corollary 2 (arXiv:2609.35973v1, p. 2), finite multipartite entanglement. The Gibbs state `g_β` has
(i) entanglement depth and (ii) entanglement width bounded by `C_β`. -/
theorem corollary_2 (N r : ℕ) [NeZero N] (H : RingHam N r) (β : ℝ) (hβ : 0 ≤ β) :
    -- (i) entanglement depth ≤ C_β
    (∃ k : ℕ, (k : ℝ) ≤ Cbeta r β ∧ DepthLE (H.gibbs β) k) ∧
      -- (ii) entanglement width ≤ C_β
      (∃ k : ℕ, (k : ℝ) ≤ Cbeta r β ∧ WidthLE (H.gibbs β) k) := by sorry

end GibbsBlockSep
