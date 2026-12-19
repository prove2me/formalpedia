-- Prove2me | Theorems.hex_db.hex_bc.Thm_TakeokaWildeNoise_eq_60
-- name    : TakeokaWildeNoise.eq_60
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:22.544777+00:00
-- url     : https://prove2.me/theorems/dbbc5102-a3d9-5390-aa86-20c80ca43ed6
-- title:
--   Eq. (60) — relative entropy variance of two thermal states
-- statement:
--   For $N_1\ge0$ and $N_2>0$,
--   $$V(\theta(N_1)\|\theta(N_2))=N_1(N_1+1)\log^2\Big(\frac{N_1}{N_1+1}\Big(\frac{N_2}{N_2+1}\Big)^{-1}\Big).$$
--   At $N_1=0$ both sides are $0$.
--
--   Differences from the source:
--   - encoding: single bosonic modes with annihilation operators â, ê and the unitaries defined by the Heisenberg relations (3)-(4) and (6)-(7) → Fock space ℓ²(ℕ), two modes ℓ²(ℕ × ℕ), no photon-number cutoff; the beam splitter and two-mode squeezer as Fock matrices U|j,k⟩ = Â^jÊ^kU|0,0⟩/√(j!k!) with Â = Uâ†U†, Ê = Uê†U† obtained by inverting (3)-(4), (6)-(7), and U|0,0⟩ the vacuum (beam splitter) or ∑ₙ G^{−1/2}((G−1)/G)^{n/2}|n,n⟩ (squeezer); channels by (2) with a coordinate partial trace; reason: the unitary is determined by the Heisenberg relations up to a global phase, which does not change the channel; checked numerically against the covariance matrix (38)-(41)
--   - encoding: log without base → natural logarithm; reason: every formula of the paper is base-consistent; V, the fidelity and the QFI conversions use natural log
--   - encoding: V(ρ‖σ) = Tr{ρ[log ρ − log σ − D(ρ‖σ)]²} → relEntVar through complete eigenbases ρ = ∑λᵢ|bᵢ⟩⟨bᵢ|, σ = ∑μⱼ|cⱼ⟩⟨cⱼ| as the variance of log λᵢ − log μⱼ under Pᵢⱼ = λᵢ|⟨bᵢ,cⱼ⟩|², value +∞ on support failure or infinite second moment; reason: Tr ρ(log ρ − log σ)^k = ∑ᵢⱼ λᵢ|⟨bᵢ,cⱼ⟩|²(log λᵢ − log μⱼ)^k for k = 1, 2, so the value is the same
--   - encoding: N^2_B ≥ 0 → N₂ > 0; reason: at N₂ = 0 < N₁ the relative entropy is infinite and V is undefined (the logarithm in (60) is +∞); at N₁ = N₂ = 0 the formula is 0·log²(0/0); only undefined cases are excluded
--   - encoding: N^1_B(N^1_B+1) log²(...) at N^1_B = 0 → Lean's Real.log 0 = 0, so the right side is 0; reason: V(θ(0)‖θ(N₂)) = 0 for the pure vacuum, matching the paper's 0·log²0 read as 0
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eq. (60), p. 8

import Mathlib
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic

open scoped ENNReal

namespace TakeokaWildeNoise

/-- Eq. (60) (arXiv:1611.09165v1, p. 8): for thermal states with `N₁ ≥ 0` and `N₂ > 0`,
`V(θ(N₁)‖θ(N₂)) = N₁(N₁+1) log²((N₁/(N₁+1)) (N₂/(N₂+1))⁻¹)` (at `N₁ = 0` both sides are `0`,
the vacuum having zero variance). -/
theorem eq_60 (N₁ N₂ : ℝ) (hN₁ : 0 ≤ N₁) (hN₂ : 0 < N₂) :
    relEntVar (thermal N₁) (thermal N₂) =
      ENNReal.ofReal (N₁ * (N₁ + 1) * Real.log ((N₁ / (N₁ + 1)) * (N₂ / (N₂ + 1))⁻¹) ^ 2) := by sorry

end TakeokaWildeNoise
