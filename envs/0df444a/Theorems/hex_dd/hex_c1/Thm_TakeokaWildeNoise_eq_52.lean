-- Prove2me | Theorems.hex_dd.hex_c1.Thm_TakeokaWildeNoise_eq_52
-- name    : TakeokaWildeNoise.eq_52
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:22.073091+00:00
-- url     : https://prove2.me/theorems/ddc1f42a-cf45-5f8e-9705-4b6ad877fd41
-- title:
--   Eqs. (52)-(53) — relative entropy of two thermal states
-- statement:
--   For $N_1,N_2\ge0$,
--   $$D(\theta(N_1)\|\theta(N_2))=-g(N_1,N_1)+g(N_1,N_2)=-(N_1+1)\log(N_1+1)+N_1\log N_1+(N_1+1)\log(N_2+1)-N_1\log N_2,$$
--   with $0\log0=0$. Both sides are $+\infty$ when $N_2=0<N_1$.
--
--   Differences from the source:
--   - encoding: single bosonic modes with annihilation operators â, ê and the unitaries defined by the Heisenberg relations (3)-(4) and (6)-(7) → Fock space ℓ²(ℕ), two modes ℓ²(ℕ × ℕ), no photon-number cutoff; the beam splitter and two-mode squeezer as Fock matrices U|j,k⟩ = Â^jÊ^kU|0,0⟩/√(j!k!) with Â = Uâ†U†, Ê = Uê†U† obtained by inverting (3)-(4), (6)-(7), and U|0,0⟩ the vacuum (beam splitter) or ∑ₙ G^{−1/2}((G−1)/G)^{n/2}|n,n⟩ (squeezer); channels by (2) with a coordinate partial trace; reason: the unitary is determined by the Heisenberg relations up to a global phase, which does not change the channel; checked numerically against the covariance matrix (38)-(41)
--   - encoding: log without base → natural logarithm; reason: every formula of the paper is base-consistent; V, the fidelity and the QFI conversions use natural log
--   - encoding: g(x, y) for x, y ≥ 0 including log 0 → the right side as ENNReal.ofReal of the real expression with 0·log 0 = 0, and ⊤ when N₂ = 0 < N₁; reason: g(x, 0) = +∞ for x > 0; Lean's Real.log 0 = 0 is only used where it is multiplied by 0
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eq. (52), p. 7

import Mathlib
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic

open scoped ENNReal

namespace TakeokaWildeNoise

/-- Eqs. (52)-(53) (arXiv:1611.09165v1, p. 7): for thermal states `θ(N₁)`, `θ(N₂)` with
`N₁, N₂ ≥ 0`,
`D(θ(N₁)‖θ(N₂)) = −g(N₁, N₁) + g(N₁, N₂)
  = −(N₁+1) log(N₁+1) + N₁ log N₁ + (N₁+1) log(N₂+1) − N₁ log N₂`,
read with `0 log 0 = 0`; the value is `+∞` when `N₂ = 0 < N₁`. -/
theorem eq_52 (N₁ N₂ : ℝ) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) :
    relEnt (thermal N₁) (thermal N₂) =
        (if N₂ = 0 ∧ 0 < N₁ then ⊤ else ENNReal.ofReal (-gfun N₁ N₁ + gfun N₁ N₂)) ∧
    relEnt (thermal N₁) (thermal N₂) =
        (if N₂ = 0 ∧ 0 < N₁ then ⊤ else
          ENNReal.ofReal (-(N₁ + 1) * Real.log (N₁ + 1) + N₁ * Real.log N₁ +
            (N₁ + 1) * Real.log (N₂ + 1) - N₁ * Real.log N₂)) := by sorry

end TakeokaWildeNoise
