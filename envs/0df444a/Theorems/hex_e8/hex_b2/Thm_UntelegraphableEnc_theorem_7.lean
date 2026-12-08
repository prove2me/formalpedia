-- Prove2me | Theorems.hex_e8.hex_b2.Thm_UntelegraphableEnc_theorem_7
-- name    : UntelegraphableEnc.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:06:23.280751+00:00
-- url     : https://prove2.me/theorems/e8b2dc3a-aa1c-563f-85f9-d23f99624932
-- title:
--   Theorem 7 — collusion-resistant security of Q_{r,n}: t(Q_{r,n}|A) ≤ 1/2 + 7Q/√r
-- statement:
--   **Theorem 7.** Let $\mathcal A$ be a telegraphing-distinguishing attack with collusion against $\mathcal Q_{r,n}$ (Definition 6), with $Q$ rounds. Then
--   $$t(\mathcal Q_{r,n}|\mathcal A)\le\frac12+\frac{7Q}{\sqrt r}.$$
--   This holds for every $r\ge1$, every $n$ and every attack: any number $Q\ge1$ of adaptive rounds, finite $X$, memories $H_i$ of any finite dimension, generalised measurements choosing each round's ordered pair of distinct messages, final POVM $\{P_x\}$ on $H_Q\otimes\mathbb C^{rn}$, and guessing distributions $p(b|x,U)$ measurable in $U$.
--
--   Differences from the source:
--   - reading: the garbled value formula of Definition 6, with $V^0$ printed on $H_0\otimes H$ → $V^0:H_0=\mathbb C\to H_1$ chooses the first pair, then each round appends $\sigma^k_{m^{(i)}_b}$ and $V^i:H_i\otimes H\to H_{i+1}$ ($1\le i\le Q-1$) chooses the next pair; $\{P_x\}$ on $H_Q\otimes H$; reason: the structure used in the proof of Theorem 7 (p. 20, the POVM $P_{x,m^{(1)},\dots,m^{(Q)}}$ on $H^{\otimes Q}$); the printed domain would consume a ciphertext before any pair is chosen
--   - encoding: $Q\in\mathbb N$ rounds → $Q=q+1\ge1$; reason: for $Q=0$ the printed value has no pair and no ciphertext
--   - reading: $p(b|x,U)$ integrated with no measurability stated → measurable in $U$; reason: the integral over keys must be defined
--   - encoding: finite $X$, spaces $H_i$, bits $b\in\{0,1\}$ → $X=\{0,\dots,|X|-1\}$, $H_0=\mathbb C^1$, $H_i=\mathbb C^{\dim_i}$, booleans; reason: no instance changes
--   - encoding: $r,n\in\mathbb N$ → $r\ge1$; reason: $\sigma_i=\frac1r\sum_j|j\rangle\langle j|$ is undefined at $r=0$; only an undefined case is excluded
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Theorem 7, p. 20

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme
import Definitions.hex_7f.hex_4f.Def_UntelegraphableEnc_Collusion

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Theorem 7** (arXiv:2510.00903v1, Theorem 7, p. 20). Let `A` be a telegraphing-distinguishing
attack with collusion against `Q_{r,n}` (Definition 6) with `Q` rounds. Then
`t(Q_{r,n}|A) ≤ 1/2 + 7Q/√r`.

The attack has `Q = A.q + 1 ≥ 1` adaptive rounds, arbitrary finite-dimensional memories, generalised
measurements choosing each round's pair of distinct messages, a final POVM and key-measurable
guesses `p(b|x, U)`. -/
theorem theorem_7 (r n : ℕ) (hr : 1 ≤ r) (A : CollusionAttack (haarQECM r n))
    (hA : IsCollusionAttack A) :
    collusionValue A ≤ 1 / 2 + 7 * ((A.q + 1 : ℕ) : ℝ) / Real.sqrt r := by sorry

end UntelegraphableEnc
