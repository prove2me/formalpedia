-- Prove2me | Theorems.hex_fc.hex_1e.Thm_PersuasionStopping_theorem_2
-- name    : PersuasionStopping.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:33.013233+00:00
-- url     : https://prove2.me/theorems/fc1ee85d-2098-5704-b99d-b58543de1dae
-- title:
--   Theorem 2 — optimality of Suspense^{t1}-ℓ^{t2}: necessary conditions (a)-(c), sufficient conditions (a)-(d)
-- statement:
--   In the binary environment on $[0,\bar T]$, $\bar T>t_2$, let $\Psi$ be as in (1) and $0\le t_1<t_2<\mu^{*-1}_{t_1}(1)$ (with $t_1<\mu_0$). If the Suspense$^{t_1}$-$\ell^{t_2}$ distribution $f^\ell_{t_1,t_2}$ solves (R), then
--   (a) $\Delta v+\Delta h(t_2)=h'_r(t_2)$; (b) $\Psi(t_1,t_2)\ge h'_\ell(t_1)$, with equality when $t_1>0$; (c) $h''_\ell(t_1)\,t_1\le0$ and $h''_r(t_2)\le\Delta h'(t_2)$.
--   Conversely, if (a)-(c) hold and (d) $h''_\ell(t),h''_r(t)\le0$ for $0\le t<t_1$ and $\max\{h''_r(t),0\}\le\Psi_t(t,t_2)-h'_\ell(t)$ for $t_1\le t\le\bar T$, then $f^\ell_{t_1,t_2}$ solves (R).
--
--   Differences from the source:
--   - reading: "the strategy is optimal" → its belief-time distribution solves (R) for the binary model; reason: the paper works with (R) "for the remainder of the paper" (p. 7); by Lemma 3 this is optimality in (P)
--   - reading: Section 3 fixes no time space → any [0, Tbar] with Tbar > t2; reason: the strategy's support lies in [0, t2]; the necessity proof perturbs t2 both ways
--   - reading: h_ℓ, h_r "differentiable" → twice differentiable on [0, ∞), with h′, h″ given as functions (one-sided derivatives at 0); reason: conditions (c) and (d) use h″
--   - encoding: the normalization v_r ≥ v_ℓ (p. 9) → a hypothesis vl ≤ vr; reason: standing normalization of §3.1
--   - reading: V at μ = 1/2 → the larger of the two action payoffs; reason: the definition of V selects the principal's preferred action among the agent's maximizers (p. 6)
--   - reading: the Suspense^{t1}-ℓ^{t2} strategy → f^ℓ_{t1,t2}: mass 1 − (2μ0 − t1) at (0, t1), density (2μ0 − t1)e^{t1−t} on belief 0 over (t1, t2), mass (2μ0 − t1)e^{t1−t2} at (μ*_{t1}(t2), t2); reason: read off the construction (p. 10) and the law in the necessity proof (p. 36); E_f[μ] = μ0
--   - encoding: 0 ≤ t1 < t2 < μ*⁻¹_{t1}(1) → the same, with μ*⁻¹_{t1}(1) = t1 + log((2μ0 − t1)/μ0), and t1 < μ0; reason: footnote 5 ("t1 < μ0 is required"); the hypothesis also keeps Real.log away from nonpositive arguments
--   - encoding: Ψ_t(t, t2) → derivWithin (Ψ(·, t2)) (Ici t) t, the right derivative; reason: one-sided at t = 0, where h′ is defined only on [0, ∞)
--   - reading: (d) "∀ t < t1", "∀ t ≥ t1" → t ∈ [0, t1) and t ∈ [t1, Tbar]; reason: times of the time space
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Theorem 2, p. 11

import Mathlib
import Definitions.hex_5c.hex_d2.Def_PersuasionStopping_Binary

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Theorem 2** (Optimality of Suspense-ℓ; arXiv:2406.12278v4, Theorem 2, p. 11). In the binary
environment (§3.1) on the time space `[0, Tbar]`, `Tbar > t2`, let `Ψ(t, t2)` be as in (1) and
`0 ≤ t1 < t2 < μ*_{t1}⁻¹(1)` (with `t1 < μ0`, footnote 5). If the `Suspense^{t1}-ℓ^{t2}` strategy is
optimal (its belief-time distribution `f^ℓ_{t1,t2}` solves (R)), then
(a) `Δv + Δh(t2) = h'_r(t2)`, (b) `Ψ(t1, t2) ≥ h'_ℓ(t1)`, with equality when `t1 > 0`,
(c) `h''_ℓ(t1) · t1 ≤ 0` and `h''_r(t2) ≤ Δh'(t2)`.
Conversely, if (a)–(c) hold and (d) `h''_ℓ(t), h''_r(t) ≤ 0` for `t < t1` and
`max{h''_r(t), 0} ≤ Ψ_t(t, t2) − h'_ℓ(t)` for `t ≥ t1`, then the strategy is optimal. -/
theorem theorem_2 (Tbar μ0 vl vr t1 t2 : ℝ) (hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ)
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) (hv : vl ≤ vr)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0) (ht2 : t2 < Binary.muStarInv μ0 t1)
    (hT : t2 < Tbar) :
    ((Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fL μ0 t1 t2) →
      vr - vl + (hr t2 - hl t2) = hr1 t2 ∧
      (hl1 t1 ≤ Binary.psiL hl1 hr1 t1 t2 ∧ (0 < t1 → Binary.psiL hl1 hr1 t1 t2 = hl1 t1)) ∧
      (hl2 t1 * t1 ≤ 0 ∧ hr2 t2 ≤ hr1 t2 - hl1 t2)) ∧
    (vr - vl + (hr t2 - hl t2) = hr1 t2 → (hl1 t1 ≤ Binary.psiL hl1 hr1 t1 t2 ∧ (0 < t1 → Binary.psiL hl1 hr1 t1 t2 = hl1 t1)) → (hl2 t1 * t1 ≤ 0 ∧ hr2 t2 ≤ hr1 t2 - hl1 t2) →
      ((∀ t, 0 ≤ t → t < t1 → hl2 t ≤ 0 ∧ hr2 t ≤ 0) ∧
        ∀ t, t1 ≤ t → t ≤ Tbar →
          max (hr2 t) 0 ≤ derivWithin (fun s => Binary.psiL hl1 hr1 s t2) (Ici t) t - hl1 t) →
      (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fL μ0 t1 t2)) := by sorry

end PersuasionStopping
