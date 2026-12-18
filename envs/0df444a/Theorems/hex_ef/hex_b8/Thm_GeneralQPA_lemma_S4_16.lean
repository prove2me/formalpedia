-- Prove2me | Theorems.hex_ef.hex_b8.Thm_GeneralQPA_lemma_S4_16
-- name    : GeneralQPA.lemma_S4_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:24.422944+00:00
-- url     : https://prove2.me/theorems/efb8af84-f02e-594e-8cd5-6b4ef04325e2
-- title:
--   Lemma S4.16 — limit of the intensive prefactor $C_n$ of Eq. (S165)
-- statement:
--   Let $p$ be a nondegenerate sorted spectrum and $0<\epsilon<\min_{i<j}D_{i,j}$. For a sector with $[\bar\varsigma]\in R_\epsilon$ and the overhang removal rule (removals $m_\ell=\varsigma_\ell-\mu_\ell$, terminal row $i^*$), the prefactor
--
--   $$C_n=\frac{m!}{m_k!}\prod_{\ell=k+1}^{i^*}\frac1{(\tilde\Delta_{k,\ell}+1)^{\overline{m_\ell}}}$$
--
--   of Eq. (S165) satisfies, with $R=m/n$ and $\bar\Delta_{k,\ell}=\Delta_{k,\ell}/n$,
--
--   $$C_n=\prod_{\ell=k+1}^{i^*}\frac{\bar\Delta_{k,\ell}}{R}+O^{(n)}_{d,\epsilon}(n^{-1}),$$
--
--   uniformly in $m$ and in the sector.
--
--   Differences from the source:
--   - reading: O^{(n)}_{d,ϵ}(n^{−1}) → one constant for all m ≥ 1 and all sectors with [ς̄] ∈ R_ϵ; reason: the subscript excludes m and the sector (Section S1 A)
--   - reading: the asymptotic standing assumptions → p sorted and strictly decreasing, 0 < ϵ < min_{i<j} D_{i,j}; reason: Eq. (35) and Section S6 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.16, p. 29 (PDF 45)

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.16 (Intensive prefactor under overhang removal), PDF 45. For `[ς̄] ∈ R_ϵ`,
`R = m/n` and `∆̄_{k,ℓ} = ∆_{k,ℓ}/n`, the prefactor `C_n` of Eq. (S165) satisfies
`C_n = Π_{ℓ=k+1}^{i*} ∆̄_{k,ℓ}/R + O^{(n)}_{d,ϵ}(n^{−1})` (Eq. (S166)), uniformly in `m` and the sector. -/
theorem lemma_S4_16 {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : IsAdmissibleEps p ϵ) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m → ∀ ς ∈ partitionsOf d n,
      normalized ς n ∈ typicalRegion p ϵ →
        |intensivePrefactor ς k m -
            ∏ ℓ ∈ Finset.univ.filter (fun ℓ => k < ℓ ∧ ℓ ≤ terminalRow ς k m),
              nGap (normalized ς n) k ℓ / ((m : ℝ) / n)| ≤ K / n := by sorry

end GeneralQPA
