-- Prove2me | Theorems.hex_db.hex_a2.Thm_AmortizedEnt_proposition_13
-- name    : AmortizedEnt.proposition_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:00.553669+00:00
-- url     : https://prove2.me/theorems/dba275cb-4ea8-543e-aad8-19725e646216
-- title:
--   Proposition 13 — weak converse $(1-\varepsilon)\frac{\log_2K}n\le E^A_R(\mathcal N)+\frac1nh_2(\varepsilon)$
-- statement:
--   For every $(n,K,\varepsilon)$ secret-key-agreement protocol over a channel $\mathcal N$ (so $n\ge1$, $\varepsilon\in[0,1]$),
--   $$(1-\varepsilon)\frac{\log_2K}{n}\le E^A_R(\mathcal N)+\frac1nh_2(\varepsilon),\qquad h_2(\varepsilon)=-\varepsilon\log_2\varepsilon-(1-\varepsilon)\log_2(1-\varepsilon).$$
--   No relation between $\varepsilon$ and $K$ is assumed.
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: (n, K, ε) defined by criterion (3.11) for the purified protocol → criterion (3.13): F(ω_{K_AS_AK_BS_B}, γ) ≥ 1 − ε for a private state γ, shields arbitrary local outputs of the final LOCC channel; reason: the paper states (3.11) and (3.13) are fully equivalent; every purified protocol's shields are local outputs, so the class contains the paper's
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Proposition 13, p. 16 (PDF p. 16)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
import Definitions.hex_f0.hex_71.Def_AmortizedEnt_Protocols
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Proposition 13** (arXiv:1707.07721v3, p. 16, Eq. (3.16)). For every `(n, K, ε)`
secret-key-agreement protocol over a channel `N`,
`(1 − ε) (log₂ K)/n ≤ E^A_R(N) + (1/n) h₂(ε)`, `h₂` the binary entropy. -/
theorem proposition_13 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    (N : WildeQIT.QChannel A B) (n K : ℕ) (ε : ℝ) (h : IsSKACode N n K ε) :
    (((1 - ε) * Real.logb 2 K / n : ℝ) : EReal) ≤
      amortizedREE N + ((WildeQIT.binaryEntropy ε / n : ℝ) : EReal) := by sorry

end AmortizedEnt
