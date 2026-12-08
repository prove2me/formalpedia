-- Prove2me | Theorems.hex_ee.hex_84.Thm_SmoothEntropyHT_corollary_20
-- name    : SmoothEntropyHT.corollary_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:27.604954+00:00
-- url     : https://prove2.me/theorems/ee84f411-26d7-5c48-bd57-495f0b2f5e33
-- title:
--   Corollary 20 — $C^{(1)}_\varepsilon(W)\le\chi^*_\alpha(W)+\frac1{\alpha-1}\log\frac2{(1-\varepsilon'')^2}-\log(\varepsilon''-\varepsilon)$ (corrected: $\alpha\in(1,2]$ made explicit)
-- statement:
--   Let $W:X\to D(H_B)$ be a channel, $0<\varepsilon<\varepsilon''<1$ and $\alpha\in(1,2]$. Then
--   $$C^{(1)}_\varepsilon(W)\le\chi^*_\alpha(W)+\frac1{\alpha-1}\log\frac2{(1-\varepsilon'')^2}-\log(\varepsilon''-\varepsilon)\qquad(32).$$
--   The bound is stated exactly as printed; the one-line proof ("immediate from (31) and Lemma 17") would add the term $-\log\sqrt{1-(1-\varepsilon'')^2}\ge0$, so the printed inequality is stronger than that derivation, but it is still true (see the moderation notes).
--
--   Differences from the source:
--   - correction: alpha is not quantified in (32) → alpha in (1, 2]; reason: the proof cites Lemma 17, which holds for alpha in (1, 2]; Corollary 21 (same page) and Sec. V A use alpha in (1, 2]; no instance with a printed range is excluded
--   - reading: 'in the setting of Theorem 19' (0 < eps' < eps < eps'' < 1) → 0 < eps < eps'' < 1; reason: eps' does not occur in (32) or its proof
--   - encoding: codes with M in N → codes with 1 ≤ M; reason: M = 0 messages is not a code (p_e would divide by 0)
--   - encoding: C^(1)_eps and chi*_alpha with values in [-inf, +inf] (log 0 = -inf, +inf off support) → C^(1)_eps and chi*_alpha valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Corollary 20, p. 11

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_51.hex_1d.Def_SmoothEntropyHT_Channels

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Corollary 20, Eq. (32), p. 11 (`α ∈ (1, 2]` as in Lemma 17): for a channel `W : X → D(H_B)`,
`0 < ε < ε'' < 1` and `α ∈ (1, 2]`,
`C^{(1)}_ε(W) ≤ χ*_α(W) + (1/(α − 1)) log (2/(1 − ε'')²) − log (ε'' − ε)`. -/
theorem corollary_20 {X b : Type} [Fintype b] [DecidableEq b]
    (W : X → Matrix b b ℂ) (hW : IsChannel W)
    (ε ε'' : ℝ) (h0 : 0 < ε) (h1 : ε < ε'') (h2 : ε'' < 1) (α : ℝ) (hα : α ∈ Set.Ioc 1 2) :
    oneShotCap ε W ≤ chiAlphaStar α W +
      (((1 / (α - 1)) * Real.logb 2 (2 / (1 - ε'') ^ 2) - Real.logb 2 (ε'' - ε) : ℝ) :
        EReal) := by sorry

end SmoothEntropyHT
