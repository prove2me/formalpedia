-- Prove2me | Theorems.hex_e6.hex_1e.Thm_ClassicalSimQ_binary_qutrit_simulation
-- name    : ClassicalSimQ.binary_qutrit_simulation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:00.898098+00:00
-- url     : https://prove2.me/theorems/e61e7821-20c8-5c9e-8d94-f9a420511320
-- title:
--   Eq. (386) — pure qutrit states and binary projective measurements: exact simulation with $d_C\le9328$
-- statement:
--   Restrict qutrit communication to pure states $P_x$, $x\in\mathbb{CP}^2$, and binary projective measurements $M_y=\{P_y,\mathbb 1_3-P_y\}$, $y\in\mathbb{CP}^2$, with outcome $0$ for $P_y$. These statistics,
--   $$
--   p_Q(0\mid x,y)=|\langle x|y\rangle|^2,\qquad p_Q(1\mid x,y)=1-|\langle x|y\rangle|^2,
--   $$
--   admit an exact classical simulation with shared randomness, a jointly measurable encoder $p_A(c\mid x,\lambda)$ and decoder $p_B(b\mid y,c,\lambda)$, and message dimension
--   $$
--   d_C\le 9328<2^{14}.
--   $$
--
--   This binary protocol is the building block of the general qutrit simulation of Theorem D.1.
--
--   Differences from the source:
--   - reading: pure qutrit states and binary projective measurements → pure states $P_x$ and the rank-one binary measurements $\{P_y,\mathbb 1_3-P_y\}$ of Eq. (299); reason: App. D.1 restricts to exactly these, and the protocol of App. D.2 simulates them
--   - encoding: shared randomness on an arbitrary probability space $(\Lambda,\Sigma_\Lambda,\mu)$ → $\Lambda$ a type in an arbitrary universe $u$ with a σ-algebra and a probability measure; reason: every probability space has a carrier type; the statement holds in every universe
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, App. D.2.3, p. 53, Eq. (386); scenario: App. D.1, p. 41, Eqs. (299)-(300)

import Mathlib
import Definitions.hex_52.hex_40.Def_ClassicalSimQ_FamilySim

namespace ClassicalSimQ

universe u

/-- **Exact binary qutrit simulation** (de Gois, Santos and Vieira, arXiv:2609.04182v1,
App. D.2.3, p. 53, Eq. (386)). Pure qutrit states `P_x` and binary projective measurements
`M_y = {P_y, 1₃ − P_y}` (`x, y ∈ ℂP²`, Eq. (299)) admit an exact classical simulation with
message dimension `d_C ≤ 9328 < 2^14`. -/
theorem binary_qutrit_simulation : ∃ dC : ℕ, dC ≤ 9328 ∧ Nonempty (RayFamilySim.{u} 3 dC) := by sorry

end ClassicalSimQ
