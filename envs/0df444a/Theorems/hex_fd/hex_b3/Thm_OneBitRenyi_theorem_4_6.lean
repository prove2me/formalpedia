-- Prove2me | Theorems.hex_fd.hex_b3.Thm_OneBitRenyi_theorem_4_6
-- name    : OneBitRenyi.theorem_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:11.514427+00:00
-- url     : https://prove2.me/theorems/fdb36281-3553-524b-9810-5144ff2bfd5a
-- title:
--   Theorem 4.6 — all-order finite-dimensional criterion $\inf_p\Delta^\Omega_p(\Phi_\pi)\ge\delta_{r,K,C}$
-- statement:
--   Let $r,d\ge2$, $K=2rd$, and let $\pi:G_{r,d}\to O(m)$ be a real orthogonal representation whose branch tuple $W=(\pi(s))_{s\in S}$ satisfies $\Gamma_K(W)\le C$. With $a,b$ as in (22), $\beta_r=2(r-1)/r$, $\alpha_r=\log4-\frac34\log3+\frac14\log\beta_r$ (48) and $\delta_{r,K,C}=\min\{D_{r,K,C},\alpha_r-2\log a,\frac34\log K+\frac14\log2-2\log b\}$ (49),
--
--   $$
--   \inf_{p\in[0,\infty]}\Delta^\Omega_p(\Phi_\pi)\ge\delta_{r,K,C}.\qquad(50)
--   $$
--
--   In particular, if $\delta_{r,K,C}>0$, then $2H_{\min,p}(\Phi_\pi)-H_{\min,p}(\Phi_\pi^{\otimes2})>0$ for every $p\in[0,\infty]$. Here $H_{\min,p}(\Phi_\pi^{\otimes2})$ is minimized over all states on $\mathbb C^m\otimes\mathbb C^m$, entangled ones included.
--
--   Differences from the source:
--   - encoding: input dimension $m$ → `0 < m`; reason: the Bell vector (6) and $\mathcal D(\mathbb C^m)$ need $m\ge1$; excludes only the undefined case $m=0$
--   - encoding: $c\le\inf_{p\in[0,\infty]}\Delta^\Omega_p$ → `∀ p : ℝ≥0∞, c ≤ bellGap p Φ`; reason: equivalent; no infimum default can carry the bound
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Theorem 4.6, p. 15

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_b9.hex_dd.Def_OneBitRenyi_Radius
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model

open Matrix
open scoped ENNReal ComplexOrder

namespace OneBitRenyi

/-- **Theorem 4.6** (all-order finite-dimensional criterion), arXiv:2609.18747v1, pp. 15–16. Let
`π : G_{r,d} → O(m)` be a real orthogonal representation whose branch tuple `W = (π(s))_{s ∈ S}`
satisfies `Γ_K(W) ≤ C`. With `a = 1 + C²/K`, `b = 1 + C`, `β_r = 2(r−1)/r`,
`α_r = log 4 − (3/4) log 3 + (1/4) log β_r` (48) and
`δ_{r,K,C} = min {D_{r,K,C}, α_r − 2 log a, (3/4) log K + (1/4) log 2 − 2 log b}` (49):
`inf_{p ∈ [0,∞]} Δ^Ω_p(Φ_π) ≥ δ_{r,K,C}` (50). In particular, if `δ_{r,K,C} > 0` then
`2 H_{min,p}(Φ_π) − H_{min,p}(Φ_π^{⊗2}) > 0` for every `p ∈ [0, ∞]`. -/
theorem theorem_4_6 (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) {m : ℕ} (hm : 0 < m)
    (π : G r d →* Matrix.orthogonalGroup (Fin m) ℝ) (C : ℝ)
    (hC : GammaK (fun s : S r d => cplx (π s).1) ≤ C) :
    let Φ := chanRep (S r d) (fun g => (π g).1)
    let K : ℝ := 2 * r * d
    (∀ p : ℝ≥0∞, deltaCert r K C ≤ bellGap p Φ) ∧
    (0 < deltaCert r K C → ∀ p : ℝ≥0∞, 0 < 2 * Hmin p Φ - Hmin p (tensorMap Φ Φ)) := by sorry

end OneBitRenyi
