-- Prove2me | Theorems.hex_ef.hex_be.Thm_MixedTomoReduction_lemma_4_3
-- name    : MixedTomoReduction.lemma_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:20.011941+00:00
-- url     : https://prove2.me/theorems/efbe2c4c-2e05-5509-8be0-5b58e4116538
-- title:
--   Moment bounds for the design-based single-copy estimator
-- statement:
--   Let $d\ge1$, $t=6d+1$, and let $P$ be a $\tfrac12$-approximate unitary $t$-design on $U(d)$. Let $|v\rangle$ be a unit vector; draw $V\sim P$, measure $V|v\rangle\langle v|V^\dagger$ in the computational basis with outcome $j\in[d]$, and set $\hat\rho=(d+1)V^\dagger|j\rangle\langle j|V-I_d$. Then for every unit vector $|z\rangle$ and every integer $k\ge2$,
--   $$\mathbf E\big[|\langle z|(\hat\rho-|v\rangle\langle v|)|z\rangle|^k\big]\le41\cdot6^{k-2}\,k!. \tag{18}$$
--
--   These Bernstein-type moment bounds give the concentration of Lemma 4.5.
--
--   Differences from the source:
--   - generalization: P the approximate t-design of Theorem 4.2 on U(d), d a power of two → every probability measure P on U(d) that is a 1/2-approximate (6·d+1)-design, any dimension; reason: the statistical argument (Lemmas 4.3, 4.5) uses only the design property; the design of Theorem 4.2 is one such P
--   - reading: "for all |z⟩" → for all unit vectors z; reason: Dirac kets denote states; the proof uses ‖ |z⟩⟨z| ‖₁ = 1, and the bound scales with ‖z‖^{2k}
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 25, Lemma 4.3, Eq. (18)

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 4.3 (p. 25), Eq. (18): `E[|⟨z|(ρ̂ − |v⟩⟨v|)|z⟩|^k] ≤ 41 · 6^{k−2} k!`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_4_3 (d : ℕ) (hd : 1 ≤ d) (P : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    (hP : IsApproxDesign (1 / 2) (6 * d + 1) P) (v : Fin d → ℂ) (hv : IsUnitVec v)
    (z : Fin d → ℂ) (hz : IsUnitVec z) (k : ℕ) (hk : 2 ≤ k) :
    ∫ ω, ‖braket z ((gkktSnapshot ω - pure v) *ᵥ z)‖ ^ k ∂(gkktLaw1 P (pure v)) ≤
      41 * 6 ^ (k - 2) * (k.factorial : ℝ) := by sorry

end MixedTomoReduction
