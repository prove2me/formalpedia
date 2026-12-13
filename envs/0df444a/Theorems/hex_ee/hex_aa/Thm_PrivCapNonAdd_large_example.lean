-- Prove2me | Theorems.hex_ee.hex_aa.Thm_PrivCapNonAdd_large_example
-- name    : PrivCapNonAdd.large_example
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:35.167979+00:00
-- url     : https://prove2.me/theorems/eeaa63aa-804c-5eab-a72a-ccb5d206c0dc
-- title:
--   Large-violation example — $\chi(\mathcal N)\le4$, $C(\mathcal N)=\chi(\mathcal N)$, $Q_E(\mathcal N)=\frac12\log d$ (pp. 3–4)
-- statement:
--   Let $d,n\ge1$ and let $\mathcal B_\nu=(|b^{(\nu)}_1\rangle,\dots,|b^{(\nu)}_d\rangle)$, $\nu=1,\dots,n$, be orthonormal bases of $\mathbb C^d$ such that for all states $\rho$
--   $$\frac1n\sum_{\nu=1}^nH(\mathcal B_\nu|\rho)\ \ge\ \log_2d-4,\qquad H(\mathcal B_\nu|\rho)=-\sum_{i=1}^d\langle b^{(\nu)}_i|\rho|b^{(\nu)}_i\rangle\log_2\langle b^{(\nu)}_i|\rho|b^{(\nu)}_i\rangle.$$
--   Then the channel $\mathcal N(\rho)=\sum_{\nu=1}^n\sum_{i=1}^d\frac1n\langle b^{(\nu)}_i|\rho|b^{(\nu)}_i\rangle|i\rangle\langle i|^B\otimes|\nu\rangle\langle\nu|^{B'}$ from $d$ to $dn$ dimensions satisfies $\chi(\mathcal N)\le4$, $C(\mathcal N)=\chi(\mathcal N)$ and $Q_E(\mathcal N)=\frac12\log_2d$.
--
--   Differences from the source:
--   - generalization: the n = ⌊(log d)^4⌋ bases of [23, Theorem V.1], which exist in sufficiently large dimension d → any d, n ≥ 1 and any orthonormal bases (columns of unitaries B_ν) satisfying the entropy bound; reason: the paper's derivation uses only the entropy bound; the bases of [23] are an instance, and their existence is quoted, not proved, in the paper
--   - reading: Q_E(N), the entanglement-assisted quantum capacity of N [21] → QE: the BSST formula max_ρ ½[H(ρ) + H(N(ρ)) − H((id ⊗ N)φ_ρ)] with the canonical purification φ_ρ; reason: the paper uses Q_E only through this formula, quoted from [21] on p. 3; the operational theorem of [21] is not part of the mission
--   - encoding: max over finite ensembles {p_i, ρ_i} (χ, P^(1)) or over states ρ (Q^(1), Q_E) → sSup of the set of attained values (sSup of a nonempty set bounded above by log2 of the output dimension); reason: the maximum, where attained, is the supremum; no default value of sSup enters, since each set is nonempty for a nonzero input space and bounded above
--   - encoding: C = lim_n χ(N^{⊗n})/n, P = lim_n P^(1)(N^{⊗n})/n, Q = lim_n Q^(1)(N^{⊗n})/n (Eqs. (2)–(4)) → capC, capP, capQ: the supremum over n ≥ 1 of the same ratios; reason: each single-letter quantity is superadditive on tensor powers (product ensembles), so by Fekete's lemma the limit exists and equals the supremum; the statement never uses the default value of a limit
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, Large-violation example (pp. 3-4), pp. 3–4

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_8e.hex_fc.Def_PrivCapNonAdd_Examples

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, pp. 3–4 (large additivity violations): for `d, n ≥ 1` and orthonormal bases
`ℬ_1, …, ℬ_n` of `ℂ^d` (the columns of unitaries `B_ν`) with `(1/n) Σ_ν H(ℬ_ν|ρ) ≥ log₂ d − 4`
for every state `ρ`, the channel `𝒩(ρ) = Σ_ν Σ_i (1/n)⟨b^{(ν)}_i|ρ|b^{(ν)}_i⟩ |i⟩⟨i| ⊗ |ν⟩⟨ν|`
satisfies `χ(𝒩) ≤ 4`, `C(𝒩) = χ(𝒩)` and `Q_E(𝒩) = ½ log₂ d`. -/
theorem large_example (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (B : Fin n → Ud (Fin d))
    (hB : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensity ρ →
      Real.logb 2 d - 4 ≤ (1 / (n : ℝ)) * ∑ ν, basisEntropy (B ν) ρ) :
    (mpChannel B).chi ≤ 4 ∧ (mpChannel B).capC = (mpChannel B).chi ∧
      QE (channelOf (krausIso (mpKraus B))) = Real.logb 2 d / 2 := by sorry

end PrivCapNonAdd
