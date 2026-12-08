-- Prove2me | Theorems.hex_f1.hex_50.Thm_AntisymEnt_lemma_7
-- name    : AntisymEnt.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:30.280784+00:00
-- url     : https://prove2.me/theorems/f15053b6-8851-585a-a791-78ca0a668f8c
-- title:
--   Lemma 7 — $E_F(\alpha_d^{\otimes n})\ge-\log_2P_n(d)$ and $E_C(\alpha_d)\ge-\lim_n\frac1n\log_2P_n(d)$ for $d\ge3$
-- statement:
--   For every $d\ge3$ let $P_n(d)=\max\{\operatorname{Tr}\psi_{A^n}^2:|\psi\rangle_{A^nB^n}\in(\wedge^2\mathbb C^d)^{\otimes n},\ \|\psi\|=1\}$ with $\psi_{A^n}=\operatorname{Tr}_{B^n}|\psi\rangle\langle\psi|$. Then for every $n$,
--   $$E_F(\alpha_d^{\otimes n})\ge-\log_2P_n(d)$$
--   ($E_F$ across $A^n:B^n$), and consequently
--   $$E_C(\alpha_d)\ge-\lim_{n\to\infty}\frac1n\log_2P_n(d).\qquad(11)$$
--
--   Differences from the source:
--   - reading: −lim_{n→∞} (1/n) log₂ P_n(d) in (11) → limsup_{n→∞} of −(1/n) log₂ P_n(d); reason: the limit exists (P_{m+n} ≥ P_m P_n and Fekete), so it equals the limsup; the limsup form does not depend on that and is the strongest reading
--   - reading: lim_{n→∞} in Eq. (2) → liminf_{n→∞} (E_C⁻); reason: the paper does not show that the limit exists; liminf is the smaller value, so a lower bound on E_C⁻ is the strongest form of a lower bound on E_C
--   - encoding: max over unit vectors ψ → supremum (maxPurity); reason: the unit sphere is compact, so the supremum is attained
--   - encoding: E_F as a minimum over ensembles (Eq. (7)) → infimum over finite pure-state ensembles in [0, ∞]; reason: the minimum is attained, so the infimum is the same number
--   - encoding: n copies, n ≥ 1 → every n : ℕ; reason: n = 0 is the trivial one-dimensional case, where both sides are equal; no case of the paper changes
--   - encoding: real-valued measures, possibly +∞ → values in [0, ∞] (ℝ≥0∞); real bounds enter through ENNReal.ofReal; reason: every real bound compared is nonnegative, so ofReal changes no value
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 7, p. 8

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_24.hex_97.Def_AntisymEnt_LOCC
import Definitions.hex_2c.hex_86.Def_AntisymEnt_Operational
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 7** (arXiv:0910.4151v5, p. 8, Eq. (11)). For `d ≥ 3`: (a) for every `n`,
`E_F(α_d^{⊗n}) ≥ −log₂ P_n(d)`, where `P_n(d)` is the maximal purity `Tr ψ_{A^n}²` of the
`A^n`-reduction of a unit vector `ψ ∈ (∧²ℂ^d)^{⊗n}` and `α_d^{⊗n}` is taken across `A^n : B^n`;
(b) consequently `E_C(α_d) ≥ −lim_n (1/n) log₂ P_n(d)`, stated with `limsup` on the left and `E_C⁻`
on the right. -/
theorem lemma_7 :
    (∀ d n : ℕ, 3 ≤ d →
      ENNReal.ofReal (-Real.logb 2 (maxPurity n d)) ≤ entFormation (bipPow (alphaState d) n)) ∧
    (∀ d : ℕ, 3 ≤ d →
      Filter.limsup (fun n : ℕ => ENNReal.ofReal (-(1 / (n : ℝ)) * Real.logb 2 (maxPurity n d)))
          Filter.atTop ≤ entCostLower (alphaState d)) := by sorry

end AntisymEnt
