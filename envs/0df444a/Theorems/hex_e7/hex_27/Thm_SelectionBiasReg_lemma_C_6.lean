-- Prove2me | Theorems.hex_e7.hex_27.Thm_SelectionBiasReg_lemma_C_6
-- name    : SelectionBiasReg.lemma_C_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:54.065706+00:00
-- url     : https://prove2.me/theorems/e727baa2-28de-558c-ba78-1402a4c5a4fd
-- title:
--   Lemma C.6 — the construction of Theorem C.4 satisfies Condition 2 with $R(\varepsilon)=\min\{2\eta^2\varepsilon/(c\max\{2BR,1\}),1/2\}$ (corrected: rate function codomain)
-- statement:
--   In the construction of Theorem C.4, $\Theta_0=F\times S\times D\times Q$ satisfies Condition 2 with the rate $R(0)=0$ and $R(\varepsilon)=\min\{2\eta^2\varepsilon/(c\max\{2BR,1\}),1/2\}$ for $\varepsilon>0$, where $c=(1+\eta)/2$.
--
--   Differences from the source:
--   - correction: Condition 2 with rate $R:\mathbb R_{\ge0}\to(0,1)$ for every $\varepsilon\ge0$ → Condition 2 with $R\ge0$ on $[0,\infty)$ (`Condition2`); reason: this lemma's own $R(0):=0$ lies outside the printed codomain, so the lemma is false as printed; it is the paper's evidence for the correction
--   - generalization: $D^\star$ has a density and $\mathrm{supp}(D^\star)=\mathcal X$ → $D^\star$ any probability measure on $\mathcal X$; reason: not used by the proof; specializes to the paper's construction
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma C.6, p. 58

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma C.6 (A rate function for Condition 2)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Lemma C.6, p. 58). In the construction of the proof of Theorem C.4, the
Cartesian-product class `Θ₀ = F × S × D × Q` satisfies Condition 2 with rate function `R(0) := 0`
and `R(ε) := min{(2η² / (c max{2BR, 1})) ε, 1/2}` for `ε > 0`, `c = (1 + η)/2`.

**Formalization Note.** Condition 2 is the corrected condition (`R : ℝ≥0 → ℝ≥0`); this lemma's
`R(0) := 0` is the paper's own evidence for that correction, since the printed codomain `(0, 1)`
excludes `R(0) = 0`. The construction's parameters are `C4Params`. -/
theorem lemma_C_6 {d : ℕ} (Xs : Set (Rd d)) (η R B : ℝ) (f₀ : Xs → ℝ) (Dstar : Measure Xs)
    (hP : C4Params Xs η R B f₀ Dstar) :
    Condition2 (cartesian (c4F Xs B) (c4S Xs η f₀) {Dstar} (c4Q η)) (c4Rate η B R) := by sorry

end SelectionBiasReg
