-- Prove2me | Theorems.hex_de.hex_56.Thm_QuantumOnePCA369_PauliPCA_young_case_split
-- name    : QuantumOnePCA369.PauliPCA.young_case_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:37:48.768578+00:00
-- url     : https://prove2.me/theorems/de56cee2-78fe-59c0-b51b-76b719546367
-- title:
--   Case split in Lemma 4.2: Young's inequality branch and $\lambda V-\tau/k\ge\frac14(\lambda V+t)$
-- statement:
--   Let $\lambda>0$, $V>0$ (playing the role of $\langle v|v\rangle$), $0\le\tau\le t$ (with $\tau=\mathrm{tr}(\nu)$), $k\ge1$, and let $e,r\in\mathbb R$ (with $e=\|\xi\|_\infty$ and $r=\|(I-\Pi)v\|_2^2$).
--
--   1. **Large-$t$ case.** If $t\ge\lambda V/2$ and $r$ satisfies the energy bound (2) of Lemma 4.2,
--   $$r\le\frac{\tau}{\lambda k}+\frac{2e}{\lambda},$$
--   then
--   $$r\le\frac{2t}{\lambda k}+\frac{4k\,e^2}{\lambda(\lambda V+t)} .$$
--
--   2. **Small-$t$ case.** If $t<\lambda V/2$, then
--   $$\lambda V-\frac{\tau}{k}\ \ge\ \frac12\lambda V\ \ge\ \frac14(\lambda V+t).$$
--
--   These are the two branches that conclude the proof of Lemma 4.2 (the Davis–Kahan-type bound for a non-unit spike $|v\rangle$ with noise $\nu$). In the first branch the bound (2) is converted to the target form via Young's inequality $2e\le t/k+ke^2/t$ and $\lambda V+t\le 4t$; in the second, the coefficient on the left of (4) is bounded below by a quarter of $\lambda V+t$, which feeds the subsequent estimate.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 14): "Now, if $t\ge\lambda\langle v|v\rangle/2$, then $t\ge(t+\lambda\langle v|v\rangle)/4$. Then by (2) and Young's inequality, $\|(I-\Pi)|v\rangle\|_2^2\le\frac{(\mathrm{tr}(\nu)+t)}{\lambda k}+\frac{k\|\xi\|_\infty^2}{\lambda t}\le\frac{2t}{\lambda k}+\frac{4k\|\xi\|^2_\infty}{\lambda(\lambda\langle v|v\rangle+t)}$. Alternatively, if $t<\lambda\langle v|v\rangle/2$, we have $\lambda\langle v|v\rangle-\frac{\mathrm{tr}(\nu)}{k}\ge\frac12\lambda\langle v|v\rangle\ge\frac14(\lambda\langle v|v\rangle+t)$."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem young_case_split :
    ∀ (lam vv trν t k e r : ℝ), 0 < lam → 0 < vv → 0 ≤ trν → trν ≤ t → 1 ≤ k → (lam * vv / 2 ≤ t → r ≤ trν / (lam * k) + 2 * e / lam → r ≤ 2 * t / (lam * k) + 4 * k * e ^ 2 / (lam * (lam * vv + t))) ∧ (t < lam * vv / 2 → lam * vv / 2 ≤ lam * vv - trν / k ∧ (lam * vv + t) / 4 ≤ lam * vv / 2) := by sorry

end QuantumOnePCA369.PauliPCA
