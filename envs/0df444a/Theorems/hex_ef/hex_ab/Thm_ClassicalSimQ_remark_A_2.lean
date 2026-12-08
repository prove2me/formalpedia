-- Prove2me | Theorems.hex_ef.hex_ab.Thm_ClassicalSimQ_remark_A_2
-- name    : ClassicalSimQ.remark_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:11.457266+00:00
-- url     : https://prove2.me/theorems/efab8482-e714-5f8b-9238-ae95b5f4fe27
-- title:
--   Remark A.2 — simulability is monotone in $d_C$ (up) and $d_Q$ (down)
-- statement:
--   Let $\mathrm{Sim}(d_Q,d_C)$ denote that $d_Q$-dimensional quantum communication admits an exact classical simulation with message dimension $d_C$ (Definition A.1).
--
--   1. If $d_C\le d_C'$ and $\mathrm{Sim}(d_Q,d_C)$, then $\mathrm{Sim}(d_Q,d_C')$: use the same protocol and give the extra messages probability zero.
--   2. If $d_Q\le d_Q'$ and $\mathrm{Sim}(d_Q',d_C)$, then $\mathrm{Sim}(d_Q,d_C)$: embed $d_Q$-dimensional states and measurements into dimension $d_Q'$ through an isometry $V:\mathbb C^{d_Q}\to\mathbb C^{d_Q'}$, which preserves all statistics.
--
--   In particular, if no finite classical simulation exists in dimension $d_Q$, none exists in any larger dimension. This is how Theorem B.1 passes from $d_Q=4$ to every $d_Q\ge4$.
--
--   Differences from the source:
--   - generalization: a simulation with any $d_C'>d_C$ → any $d_C'\ge d_C$; reason: the case $d_C'=d_C$ is trivial; specializes to the source
--   - generalization: if no finite simulation exists in $d_Q$, none exists in $d_Q'>d_Q$ → for $d_Q\le d_Q'$ and each fixed $d_C$, $\mathrm{Sim}(d_Q',d_C)\to\mathrm{Sim}(d_Q,d_C)$; reason: the source's restriction argument keeps the message dimension; the source claim follows by contraposition over all $d_C$
--   - encoding: shared randomness on an arbitrary probability space $(\Lambda,\Sigma_\Lambda,\mu)$ → $\Lambda$ a type in an arbitrary universe $u$ with a σ-algebra and a probability measure; reason: every probability space has a carrier type; the statement holds in every universe
--   - encoding: outcome and message sets $[n]=\{1,\dots,n\}$, $[d_C]$ → `Fin n`, `Fin dC` (0-based); reason: relabelling; same instances
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Remark A.2, p. 14, Eq. (54)

import Mathlib
import Definitions.hex_d8.hex_85.Def_ClassicalSimQ_Sim

namespace ClassicalSimQ

universe u

/-- **Remark A.2** (increasing the classical and quantum dimensions; de Gois, Santos and Vieira,
arXiv:2609.04182v1, p. 14).
(i) An exact classical simulation of `d_Q`-dimensional quantum communication with message
dimension `d_C` gives one with any larger message dimension `d_C' ≥ d_C`.
(ii) An exact simulation in quantum dimension `d_Q' ≥ d_Q` with message dimension `d_C` restricts,
through an isometry `ℂ^{d_Q} → ℂ^{d_Q'}`, to one in dimension `d_Q` with the same `d_C`; hence if
no finite simulation exists in dimension `d_Q`, none exists in any larger dimension. -/
theorem remark_A_2 :
    (∀ dQ dC dC' : ℕ, dC ≤ dC' → Sim.{u} dQ dC → Sim.{u} dQ dC') ∧
    (∀ dQ dQ' dC : ℕ, dQ ≤ dQ' → Sim.{u} dQ' dC → Sim.{u} dQ dC) := by sorry

end ClassicalSimQ
