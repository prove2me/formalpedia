-- Prove2me | Theorems.hex_ef.hex_8b.Thm_AutobidInapprox_lemma_4_3
-- name    : AutobidInapprox.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:10.582649+00:00
-- url     : https://prove2.me/theorems/ef8b9815-6f21-53e7-a8bb-650677045c3c
-- title:
--   Lemma 4.3 — most rounds of a label gadget are sound
-- statement:
--   Let $(m^{(t)},x^{(t)})_{t\le T}$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1) of the label assignment gadget (5) with labels $L$, scale $\eta>0$, $M\ge1$, $K>0$. Let $\bar m^{(t)}$ be the second highest multiplier in round $t$ and $T_{\mathrm{sound}}=\{t\in[T]:\bar m^{(t)}\le\lambda M|L|/K+1\}$. If $\lambda>1$ and $\beta\le\eta M$, then $|T_{\mathrm{sound}}|\ge T(\lambda-2)/\lambda$.
--
--   Differences from the source:
--   - generalization: the gadget (5) at scale η = 1 with β ≤ M → any scale η > 0 with β ≤ ηM; reason: footnotes 11-12: after rescaling the gadget by η the slack is rescaled; Definition 4.1 is scale invariant, and η = 1 is the printed case
--   - reading: second highest multiplier → secondHighest, which is 0 when |L| = 1; reason: for one label there is no second multiplier and every round is sound
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma 4.3, pp. 19-20 (PDF 21-22); proof p. 32 (PDF 34)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Lemma 4.3** (arXiv:2602.09110v1, pp. 19-20, 32). Consider a second-price sequence satisfying the
`β`-approximate time-average RoS constraints (Definition 4.1) of the label assignment gadget (5)
(scale `η > 0`, `M ≥ 1`, `K > 0`) over `T` rounds. Let `m̄^{(t)}` be the second highest multiplier
in round `t` and `T_sound = {t ∈ [T] : m̄^{(t)} ≤ λM|L|/K + 1}`. If `λ > 1` and `β ≤ ηM` (the
paper's `β ≤ M` at `η = 1`), then `|T_sound| ≥ T(λ − 2)/λ`. -/
theorem lemma_4_3 {L : Type} [Fintype L] (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 < K)
    (T : ℕ) (β : ℝ) (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ)
    (hseq : (labelGadget L η M K).IsSecondPriceSeq T β m x) (lam : ℝ) (hlam : 1 < lam)
    (hβ : β ≤ η * M) :
    (T : ℝ) * (lam - 2) / lam ≤
      (((Finset.Icc 1 T).filter
        (fun t => secondHighest (m t) ≤ lam * M * Fintype.card L / K + 1)).card : ℝ) := by sorry

end AutobidInapprox
