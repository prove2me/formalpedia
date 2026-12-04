-- Prove2me | Theorems.hex_f1.hex_8a.Thm_NearlyOptimalListLabeling_lemma19
-- name    : NearlyOptimalListLabeling.lemma19
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T21:45:09.48481+00:00
-- url     : https://prove2.me/theorems/f18ac0e2-3299-5ae1-bcf9-564213d9100f
-- title:
--   Lemma 19 — normalized drift estimates
-- statement:
--   Fix a nonempty subproblem insertion stream of length $\sigma$ in $m$ slots. Write $F$ for its final free fraction, $K$ for the maximum scale, and $\alpha=m/w_0$. Expectations use the random scale and a uniform insertion. With the notation of §6,
--   $$
--   \begin{aligned}
--   \mathbb E[\Lambda]&=\frac{\alpha(1-F)}{m\sigma\beta}\sum_{k=1}^{K}(1+k/K)R_k-\frac{S_0}{m\sigma},\\
--   \mathbb E[\Lambda^2]&\le\frac{8\alpha}{m\sigma\beta^2}\sum_{k=0}^{K}S_k,\\
--   \mathbb E[|\Delta-\Lambda|]&\le\frac{8\alpha}{m\sigma\beta^2}\sum_{k=0}^{K}S_k.
--   \end{aligned}
--   $$
--
--   These are the unconditioned moments after averaging over scales. The effective window parameter is computed from the rounded largest window.
--
--   **Formalization note.** The local experiment requires positive capacity, base width and maximum scale, a nonempty stream within quota and capacity, $\beta\ge600$, and $\alpha_{\mathrm{eff}}\ge100\beta$. These instantiate the standing large-parameter and capacity hypotheses. Here $\alpha_{\mathrm{eff}}=m/w_0$ uses the rounded largest window, giving the exact identity with the implemented widths.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §6, pp. 18–21. https://arxiv.org/pdf/2405.00807v1#page=19

import Definitions.hex_56.hex_22.Def_NearlyOptimalListLabeling_Windows

namespace NearlyOptimalListLabeling

theorem lemma19 (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) (hbeta : 600 ≤ E.beta)
    (halpha : 100 * E.beta ≤ E.effectiveAlpha) :
    let s := (E.directions.length : ℝ)
    let m := (E.capacity : ℝ)
    let a := E.effectiveAlpha
    let scaleSum := ∑ k ∈ Finset.range (E.maxScale + 1), E.squaredSkews k
    E.moment (fun k v => E.normalizedDrift k v) =
      a * (1 - E.finalFree) / (m * s * E.beta) *
        (∑ k ∈ Finset.Icc 1 E.maxScale,
          (1 + (k : ℝ) / E.maxScale) * E.pairedSkews k) -
        E.squaredSkews 0 / (s * m) ∧
    E.moment (fun k v => E.normalizedDrift k v ^ 2) ≤
      8 * a / (m * s * E.beta ^ 2) * scaleSum ∧
    E.moment (fun k v => |E.driftError k v|) ≤
      8 * a / (m * s * E.beta ^ 2) * scaleSum := by sorry

end NearlyOptimalListLabeling
