-- Prove2me | Theorems.hex_fa.hex_5d.Thm_NLTMGauged_proposition_24_qudit
-- name    : NLTMGauged.proposition_24_qudit
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:00.08823+00:00
-- url     : https://prove2.me/theorems/fa5d17fd-959b-5c14-a5b1-40b4c557d1e4
-- title:
--   Proposition 24, qudit extension (Appendix D, PDF 38) — one pure qudit stabilizer branch on ≤ N2^D qudits with no greater energy, also for mixtures
-- statement:
--   Proposition 24 extends to qudits and to classical mixtures: let $H$ be a Hamiltonian on $N$ qubits and let $\rho=\sum_jp_j\mathrm{Tr}_{A_j}(V_j|S_j\rangle\langle S_j|V_j^\dagger)$ be a preparation of Eq. (3) at local dimension bound $d_{\max}$ with every branch depth at most $D$. Then there is a single branch — a pure qudit stabilizer state on at most $N2^D$ qudits with local dimensions in $[2,d_{\max}]$, a circuit of depth at most $D$ of gates on at most two qudits, and $N$ retained qubits — whose output state has energy at most $\mathrm{Tr}(H\rho)$.
--
--   Differences from the source:
--   - encoding: prose extension: 'the reduced input on B is a normalized qudit stabilizer projector … one component has no greater output energy, and the same selection applies to classical mixture' → for every preparation with branch depths ≤ D there is one branch on ≤ N2^D qudits, depth ≤ D, with energy ≤ Re Tr(Hρ); reason: the conclusion the paragraph draws, for mixtures as the paragraph says
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Proposition 24, qudit extension (Appendix D, PDF 38), p. 36

import Mathlib
import Definitions.hex_e4.hex_c1.Def_NLTMGauged_Circuit

open Matrix

namespace NLTMGauged

/-- **Proposition 24, qudit extension (Appendix D, PDF 38)** (arXiv:2609.40220v1, p. 36).
Proposition 24 extends to qudits and to classical mixtures: if `ρ` has a preparation (Eq. (3)) at
local dimension bound `dmax` all of whose branches have depth at most `D`, then a single branch —
a pure qudit stabilizer state on at most `N 2^D` qudits with local dimensions in `[2, dmax]`, a
circuit of depth at most `D` of gates on at most two qudits, and `N` retained qubits — prepares a
state whose energy is at most `Tr(Hρ)`, for any Hamiltonian `H` on the `N` qubits. -/
theorem proposition_24_qudit (N D dmax : ℕ) (H : QOp (Fin N)) (hH : H.IsHermitian)
    (P : Preparation (Fin N) dmax) (hP : ∀ j, (P.branch j).V.depth ≤ D) :
    ∃ b' : Branch (Fin N) dmax, b'.M ≤ N * 2 ^ D ∧ b'.V.depth ≤ D ∧
      (H * b'.state).trace.re ≤ (H * P.state).trace.re := by sorry

end NLTMGauged
