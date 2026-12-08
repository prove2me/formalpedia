-- Prove2me | Theorems.hex_e9.hex_45.Thm_LatticeLindbladSim_theorem_2_1
-- name    : LatticeLindbladSim.theorem_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:58.410929+00:00
-- url     : https://prove2.me/theorems/e945190a-9224-5e18-8966-7008ad85bbd4
-- title:
--   Theorem 2.1 (corrected: max(1,t)) — lattice Lindbladian dynamics with O(N max(1,t) polylog) geometrically local gates and O(polylog) ancillas per site
-- statement:
--   Fix the local dimension $d$. There are constants $C>0$ and $k\in\mathbb N$, depending only on $d$, such that for every number of sites $N\ge1$, every evolution time $t>0$, every accuracy $0<\varepsilon<1$ and every 1D nearest-neighbour Lindbladian $\mathcal L=\sum_e\big(-i[h_e,\cdot]+\sum_\alpha\mathcal D_{L_{\alpha,e}}\big)$ on $N$ qudits $\mathbb C^d$ obeying Eqs. (1)–(2) ($h_e$ Hermitian, $\|h_e\|\le1$, $\sum_\alpha\|L_{\alpha,e}\|\le1$, at most $d^4-1$ jumps per edge), there is a geometrically local circuit — every site holds its qudit and $A$ ancilla qubits starting in $|0\rangle$; operations are arbitrary unitaries on one register or on two registers at the same or adjacent sites, and resets of single ancillas; all ancillas are traced out at the end — whose channel $\mathcal E$ satisfies $\|\mathcal E-e^{t\mathcal L}\|_\diamond\le\varepsilon$, with at most $C\,N\max(1,t)\log(2+N\max(1,t)/\varepsilon)^k$ operations and $A\le C\log(2+N\max(1,t)/\varepsilon)^k$ ancilla qubits per site.
--
--   Differences from the source:
--   - correction: O(Nt polylog(Nt/ε)) gates (resp. depth O(t polylog(Nt/ε))) for every evolution time t → t replaced by max(1, t) in the bounds; reason: false as printed for t ≪ 1: for t = 1/N and h_e = Z_x Z_{x+1} the printed bound allows only polylog(1/ε) gates, touching polylog many sites S; two basis inputs that agree on S (all-0 and alternating outside S) acquire a relative phase ≈ 2 rad under exp(t𝓛) but none under the circuit, so the diamond error is Ω(1); the proof writes e^{𝓛t} = (e^{𝓛t₀})^{t/t₀} with at least one full step t₀ = Θ(1/polylog). For t ≥ 1 the bound is the printed one
--   - reading: O(·), poly(·), polylog(·) in Theorem 2.1 → ∃ constants C > 0 and k ∈ ℕ (depending only on d), chosen before every other parameter, with cost ≤ C·(2 + Σ arguments)^k; log(1/x) read as log(2/x), log T as log(2T); reason: the standard meaning of a uniform asymptotic bound; the additive constants keep the bound meaningful at the boundary of the parameter range
--   - reading: O(polylog(Nt/ε)) ancillas per site → every site carries A ancilla qubits, A ≤ C log(2 + N max(1,t)/ε)^k; an ancilla may be reset (traced out and re-prepared in |0⟩) mid-circuit, each reset counting as an operation; reason: Discussion p. 28: without refreshing the algorithm uses O(t polylog(Nt/ε)) ancillas per site, and whether O(polylog) is possible then is posed as open; the paper's count therefore reuses ancillas
--   - reading: geometrically local single- and two-site gates → an operation is an arbitrary unitary on one elementary register (the site's qudit or one ancilla qubit), an arbitrary unitary on two distinct registers at the same or adjacent sites, or a reset; operations of one layer act on disjoint registers; reason: the stronger reading of 'single and two-site gates'; a gate on two whole sites with their polylog ancilla registers would make the gate count meaningless
--   - reading: accuracy ε (range not stated) → 0 < ε < 1; reason: the theorem is an asymptotic statement for small ε; for ε ≥ 1 it follows from ε = 1/2
--   - encoding: N qudits on sites 1..N, edges (x, x+1) → N = n + 1 sites Fin (n+1) (0-based), edges Fin n, edge x joining sites x and x + 1; reason: indexing only; N ≥ 1 is built in
--   - encoding: at most d⁴ − 1 jump operators per edge → exactly d⁴ − 1 jump operators per edge (LindbladData.L e : Fin (d⁴−1) → Op), unused ones zero; reason: zero jump operators contribute nothing to 𝓛 or to the dilation; every family of at most d⁴−1 jumps is padded
--   - encoding: diamond norm ‖S‖_◇ (sup over all reference dimensions) → platform RandomDimReduction.Channel.diamond: sup_{‖Y‖₁ ≤ 1} ‖(id ⊗ S)(Y)‖₁ with reference dimension equal to the input dimension, unhalved, valued in ℝ≥0∞; reason: for linear maps a reference of the input dimension attains the supremum, so the value is the same; ℝ≥0∞ avoids a junk real supremum
--   - encoding: exp(L t) → superExp t 𝓛: the matrix exponential of t·(matrix of 𝓛 in the matrix-unit basis), read back as a superoperator; reason: the superoperator exponential of a linear map on a finite-dimensional space is basis independent
-- source:
--   arXiv:2609.36203v1, Theorem 2.1, p. 3

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model

set_option autoImplicit false

open scoped ENNReal

namespace LatticeLindbladSim

/-- **Theorem 2.1** (arXiv:2609.36203v1, p. 3), corrected at small `t`. Fix the local dimension
`d`. There are constants `C > 0` and `k` (depending only on `d`) such that for every number of
sites `N = n + 1 ≥ 1`, every time `t > 0`, every accuracy `0 < ε < 1` and every 1D
nearest-neighbour Lindbladian obeying Eqs. (1)–(2), some geometrically local circuit (ancillas
start in `|0⟩`, may be reset, are traced out at the end) has a channel `E` with
`‖E − exp(t𝓛)‖_◇ ≤ ε`, at most `C·N·max(1,t)·log(2 + N·max(1,t)/ε)^k` operations and at most
`C·log(2 + N·max(1,t)/ε)^k` ancilla qubits per site. -/
theorem theorem_2_1 (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ (n : ℕ) (t ε : ℝ), 0 < t → 0 < ε → ε < 1 →
      ∀ D : LindbladData n d, D.Admissible →
        ∃ c : LatticeCircuit (n + 1) d,
          RandomDimReduction.Channel.diamond (fun X => c.channel X - lindbladExp D t X)
              ≤ ENNReal.ofReal ε ∧
            (c.gateCount : ℝ) ≤
              C * ((n : ℝ) + 1) * max 1 t *
                Real.log (2 + ((n : ℝ) + 1) * max 1 t / ε) ^ k ∧
            (c.A : ℝ) ≤ C * Real.log (2 + ((n : ℝ) + 1) * max 1 t / ε) ^ k := by sorry

end LatticeLindbladSim
