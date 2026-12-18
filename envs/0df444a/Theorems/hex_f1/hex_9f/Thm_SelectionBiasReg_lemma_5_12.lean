-- Prove2me | Theorems.hex_f1.hex_9f.Thm_SelectionBiasReg_lemma_5_12
-- name    : SelectionBiasReg.lemma_5_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:55.193112+00:00
-- url     : https://prove2.me/theorems/f19fbe23-a68c-5947-870e-466fc2b31679
-- title:
--   Lemma 5.12 — the bounded-friction class satisfies Condition 1
-- statement:
--   In Example 5.11, the Cartesian class $\Theta_{BF}=F_{BF}\times S_{BF}\times D_{BF}\times Q_{BF}$ satisfies Condition 1. Here $0<\rho_L\le\rho_U$, $G:\mathbb R\to[0,1]$ is nondecreasing with $G(t)\to1$, $F_{BF}=F_{lin}$, $Q_{BF}=\{N(0,1)\}$ and $D_{BF}$ separates distinct linear functions.
--
--   Differences from the source:
--   - encoding: $S_{BF}$ with arbitrary $\rho:\mathcal X\to[\rho_L,\rho_U]$, $h:\mathcal X\times\mathbb R\to[-C,C]$ → measurable $\rho$ and $h$; reason: Definition 4 requires jointly measurable selectors
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma 5.12, p. 34

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma 5.12** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Lemma 5.12, p. 34).
In Example 5.11 (`0 < ρ_L ≤ ρ_U < ∞`, `C < ∞`, `G : ℝ → [0, 1]` nondecreasing with
`G(t) → 1` as `t → ∞`, `F_BF = F_lin`, `Q_BF = {N(0, 1)}`, `D_BF` any class of covariate laws that
separate distinct linear functions), the Cartesian-product class
`Θ_BF := F_BF × S_BF × D_BF × Q_BF` satisfies Condition 1.

**Formalization Note.** `S_BF` keeps the members with measurable `ρ` and `h` (Definition 4's joint
measurability of selectors, `boundedFrictionS`). -/
theorem lemma_5_12 {d : ℕ} (ρL ρU C : ℝ) (G : ℝ → ℝ) (hρL : 0 < ρL) (hρ : ρL ≤ ρU)
    (hG01 : ∀ t, G t ∈ Set.Icc (0 : ℝ) 1) (hGmono : Monotone G)
    (hGlim : Filter.Tendsto G Filter.atTop (nhds 1)) (DBF : Set (Measure (Rd d)))
    (hDprob : ∀ μ ∈ DBF, IsProbabilityMeasure μ) (hsep : SeparatesLinear DBF) :
    Condition1 (cartesian (linF d) (boundedFrictionS d ρL ρU C G) DBF {gaussDensity 1}) := by sorry

end SelectionBiasReg
