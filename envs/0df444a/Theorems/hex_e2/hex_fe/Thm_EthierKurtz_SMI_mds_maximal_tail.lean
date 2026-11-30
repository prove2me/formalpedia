-- Prove2me | Theorems.hex_e2.hex_fe.Thm_EthierKurtz_SMI_mds_maximal_tail
-- name    : EthierKurtz.SMI.mds_maximal_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:36:09.731017+00:00
-- url     : https://prove2.me/theorems/e2fea8e1-9b10-44de-9bd8-532db2a2e182
-- title:
--   Uniform square-tail bound for maxima of identically distributed martingale differences
-- statement:
--   Let $(D_k)_{k\ge0}$ be square-integrable, identically distributed random variables adapted to a filtration $(\mathcal F_k)$ with $E[D_0]=0$ and $E[D_{k+1}\mid\mathcal F_k]=0$, and $M_j=\sum_{k<j}D_k$. For every $\varepsilon>0$ there is $L>0$ such that for all $\lambda\ge L$ and all $N\ge1$
--
--   $$
--   \lambda^2\,P\Big(\max_{0\le j\le N}|M_j|\ge\lambda\sqrt N\Big)\le\varepsilon .
--   $$
--
--   The point is the uniformity in $N$ together with the factor $\lambda^2$, which is stronger than Doob's inequality; it gives tightness of the rescaled martingale paths.
-- source:
--   Billingsley, Convergence of Probability Measures (1968), proof of Theorem 23.1 (tightness via maximal inequalities); Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 7, Sec. 1

import Mathlib
import Definitions.hex_03.hex_f0.Def_EthierKurtz_stationaryLpMixing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem mds_maximal_tail {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (D : ℕ → Ω → ℝ) (hadapt : ∀ k, Measurable[ℱ k] (D k))
    (hL2 : ∀ k, MemLp (D k) 2 P) (hident : ∀ k, IdentDistrib (D k) (D 0) P P)
    (hmds : ∀ k, P[D (k + 1) | ℱ k] =ᵐ[P] 0) (hcent : ∫ ω, D 0 ω ∂P = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ l : ℝ, L ≤ l → ∀ N : ℕ, 0 < N →
      l ^ 2 * (P {ω | l * Real.sqrt N ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ k ∈ Finset.range j, D k ω|)}).toReal ≤ ε := by sorry

end EthierKurtz.SMI
