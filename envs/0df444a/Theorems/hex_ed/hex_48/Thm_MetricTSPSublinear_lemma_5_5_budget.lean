-- Prove2me | Theorems.hex_ed.hex_48.Thm_MetricTSPSublinear_lemma_5_5_budget
-- name    : MetricTSPSublinear.lemma_5_5_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:13.82585+00:00
-- url     : https://prove2.me/theorems/ed481974-3d4d-5fe5-80eb-e1dd5db5aef0
-- title:
--   Lemma 5.5: $w(B)\le6D+\varepsilon\widehat M$ and $w(T^*)\ge K-11D-2\varepsilon\widehat M$
-- statement:
--   The error budget in the proof of **Lemma 5.5** (Core Alignment) of Azarmehr–Behnezhad: "$w(B)\le w(B_0)+\sum_{e\in T}(w_T(e)-w_{T_1}(e))\le2D+4D+\varepsilon\widehat M=6D+\varepsilon\widehat M$" and "$w(T_1)-w(T^*)=w(T_1\langle S\rangle)-w(T^*\langle S\rangle)\le w(T\langle S\rangle)-(K(S)-w(B))\le8D+\varepsilon\widehat M$ … Combining this with $w(T_1)\ge K-3D-\varepsilon\widehat M$ yields $w(T^*)\ge K-11D-2\varepsilon\widehat M$."
--
--   **Setting.** All quantities are reals, with $D=M-K$. Write $E=\varepsilon\widehat M$. Assume the following inputs from the earlier lemmas and the construction:
--
--   1. (Lemma 4.3) $w(T_0)\ge M-2D$;
--   2. (Lemma 5.2) $w(T_0)-w(T_1)\le2D+E$;
--   3. (overlaps) $w(B_0)\le w(T\langle S\rangle)-K(S)$, and (Lemma 4.4) $w(T\langle S\rangle)-K(S)\le2D$;
--   4. (second step of the construction of $B$) $w(B)\le w(B_0)+\bigl(M-w(T_1)\bigr)$, where $M-w(T_1)=\sum_{e\in T}(w_T(e)-w_{T_1}(e))$;
--   5. only edges of $T_1\langle S\rangle$ are shortened: $w(T_1)-w(T^*)=w(T_1\langle S\rangle)-w(T^*\langle S\rangle)$;
--   6. $w(T_1\langle S\rangle)\le w(T\langle S\rangle)$, since $T_1$ is a shortening of $T$;
--   7. (property 1) $w(T^*\langle S\rangle)=K(S)-w(B)$.
--
--   **Claim.**
--   $$w(T_1)\ge K-3D-E,\qquad w(B)\le6D+E,\qquad w(T_1)-w(T^*)\le8D+E,\qquad w(T^*)\ge K-11D-2E .$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 5.4, proof of Lemma 5.5 (pp.20-21)

import Mathlib

namespace MetricTSPSublinear

theorem lemma_5_5_budget (M K KS D εM wTS wB0 wB wT0 wT1 wT1S wTstarS wTstar : ℝ)
    (hD : D = M - K)
    (h43 : M - 2 * D ≤ wT0)
    (h52 : wT0 - wT1 ≤ 2 * D + εM)
    (hB0 : wB0 ≤ wTS - KS)
    (h44 : wTS - KS ≤ 2 * D)
    (hB : wB ≤ wB0 + (M - wT1))
    (hshort : wT1 - wTstar = wT1S - wTstarS)
    (hT1S : wT1S ≤ wTS)
    (hstarS : wTstarS = KS - wB) :
    wT1 ≥ K - 3 * D - εM ∧ wB ≤ 6 * D + εM ∧ wT1 - wTstar ≤ 8 * D + εM ∧
      wTstar ≥ K - 11 * D - 2 * εM := by sorry

end MetricTSPSublinear
