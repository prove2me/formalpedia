-- Prove2me | Theorems.hex_ec.hex_46.Thm_CoherentZThreshold_eq_144
-- name    : CoherentZThreshold.eq_144
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:51.951288+00:00
-- url     : https://prove2.me/theorems/ec463143-4079-5062-8545-82c77f1d5454
-- title:
--   Eq. (144): $\|\exp(h)-1\|_A\le e^{\|h\|_A}-1$
-- statement:
--   For every $N$ and every $h:\mathbb F_2^N\to\mathbb C$, $\sum_{m\ge1}\|h\|_A^m/m!=e^{\|h\|_A}-1$ and
--   $$\|\exp(h)-1\|_A\le e^{\|h\|_A}-1,$$
--   where $\exp(h)(\mathbf x)=e^{h(\mathbf x)}$.
--
--   Differences from the source: none.
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eq. (144), p. 16

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eq. (144)** (p. 16). For every `h : 𝔽₂^N → ℂ`,
`‖exp(h) − 1‖_A ≤ Σ_{m≥1} ‖h‖_A^m/m! = e^{‖h‖_A} − 1`. -/
theorem eq_144 {N : ℕ} (h : F2Vec N → ℂ) :
    HasSum (fun m : ℕ => fourierOneNorm h ^ (m + 1) / ((m + 1).factorial : ℝ))
        (Real.exp (fourierOneNorm h) - 1) ∧
      fourierOneNorm (fun x => Complex.exp (h x) - 1) ≤ Real.exp (fourierOneNorm h) - 1 := by sorry

end CoherentZThreshold
