-- Prove2me | Theorems.hex_db.hex_f7.Thm_InfoCausalityTLM_eq_9_10
-- name    : InfoCausalityTLM.eq_9_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:50.580532+00:00
-- url     : https://prove2.me/theorems/dbf73912-3d18-51e4-b867-fb154ef16622
-- title:
--   Eqs. (9)–(10) — the box (9) has $D=(\sqrt3/2,\sqrt3/2,1/2,-1/2)$, attains $\pi$ in Eq. (3) and is macroscopically local
-- statement:
--   The behaviour $P$ of table (9) is a binary non-signaling box with
--
--   $$
--   \langle a_0\rangle=\langle a_1\rangle=\tfrac35,\quad\langle b_0\rangle=\tfrac12,\quad\langle b_1\rangle=0,\quad
--   \langle a_0b_0\rangle=\langle a_1b_0\rangle=\tfrac9{10},\quad\langle a_0b_1\rangle=-\langle a_1b_1\rangle=\tfrac25 .
--   $$
--
--   Its re-normalized correlators (4) are $(D_{0,0},D_{1,0},D_{0,1},D_{1,1})=(\tfrac{\sqrt3}2,\tfrac{\sqrt3}2,\tfrac12,-\tfrac12)$ (10); hence
--
--   $$
--   \arcsin D_{0,0}+\arcsin D_{0,1}+\arcsin D_{1,0}-\arcsin D_{1,1}=\pi,
--   $$
--
--   so the left side of Eq. (3) takes its highest value $\pi$, the TLM criterion holds, and the box is macroscopically local.
--
--   Differences from the source:
--   - reading: the tuple (10) $(\tfrac{\sqrt3}2,\tfrac{\sqrt3}2,\tfrac12,-\tfrac12)$ → $(D_{0,0},D_{1,0},D_{0,1},D_{1,1})$; reason: computed from the printed correlators with (4): $D_{0,1}=\tfrac12$ and $D_{1,0}=\tfrac{\sqrt3}2$, so the tuple is not in the order of Eq. (3)
--   - reading: "give the highest value of $\pi$ in Eq. (3)" → the expression inside the absolute value of (3) equals $\pi$; reason: (3) bounds its absolute value by $\pi$, so the value $\pi$ is the boundary
--   - generalization: "satisfy the TLM criterion" → all four sign patterns $|\sum_{x,y}\arcsin D_{x,y}-2\arcsin D_{x',y'}|\le\pi$; reason: contains Eq. (3) as the pattern $(1,1)$
--   - reading: "these macroscopic local correlations" → membership in $Q^1$ (`MacroLocal`); reason: macroscopic locality equals $Q^1$ by Navascués–Wunderlich [11], cited by the paper
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Eqs. (9)–(10), p. 3

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_1a.hex_cd.Def_InfoCausalityTLM_MacroLocal
import Definitions.hex_5c.hex_97.Def_InfoCausalityTLM_BoxP9

namespace InfoCausalityTLM

/-- Gachechiladze and Miklin, arXiv:2609.10508v1, Eqs. (9)–(10), p. 3. The table (9) is a
non-signaling box with `⟨a₀⟩ = ⟨a₁⟩ = 3/5`, `⟨b₀⟩ = 1/2`, `⟨b₁⟩ = 0`, `⟨a₀b₀⟩ = ⟨a₁b₀⟩ = 9/10`,
`⟨a₀b₁⟩ = −⟨a₁b₁⟩ = 2/5`; its re-normalized correlators (4) are
`(D_{0,0}, D_{1,0}, D_{0,1}, D_{1,1}) = (√3/2, √3/2, 1/2, −1/2)` (10); the left side of Eq. (3)
equals `π`, so the TLM criterion holds (in all four sign patterns); and the box is macroscopically
local. -/
theorem eq_9_10 :
    IsNSBox P9 ∧
    (corrA P9 0 = 3 / 5 ∧ corrA P9 1 = 3 / 5 ∧ corrB P9 0 = 1 / 2 ∧ corrB P9 1 = 0 ∧
      corrAB P9 0 0 = 9 / 10 ∧ corrAB P9 1 0 = 9 / 10 ∧
      corrAB P9 0 1 = 2 / 5 ∧ corrAB P9 1 1 = -(2 / 5)) ∧
    (D P9 0 0 = Real.sqrt 3 / 2 ∧ D P9 1 0 = Real.sqrt 3 / 2 ∧
      D P9 0 1 = 1 / 2 ∧ D P9 1 1 = -(1 / 2)) ∧
    Real.arcsin (D P9 0 0) + Real.arcsin (D P9 0 1) + Real.arcsin (D P9 1 0)
      - Real.arcsin (D P9 1 1) = Real.pi ∧
    TLMCriterion P9 ∧
    MacroLocal P9 := by sorry

end InfoCausalityTLM
