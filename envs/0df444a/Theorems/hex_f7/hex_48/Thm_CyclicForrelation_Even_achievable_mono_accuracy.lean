-- Prove2me | Theorems.hex_f7.hex_48.Thm_CyclicForrelation_Even_achievable_mono_accuracy
-- name    : CyclicForrelation.Even.achievable_mono_accuracy
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-11-27T16:42:32.575869+00:00
-- url     : https://prove2.me/theorems/f7486646-6586-5df0-8ac7-2613f4527863
-- title:
--   Monotonicity in accuracy — an $\varepsilon$-estimator is an $\varepsilon'$-estimator for $\varepsilon\le\varepsilon'$
-- statement:
--   Let $k,n\in\mathbb N$, $\varepsilon\le\varepsilon'$, $p\in\mathbb R$ and $q\in\mathbb N$. If some randomized nonadaptive algorithm with total cost at most $q$ at every seed estimates the normalized cyclic trace $T_k$ to additive error $\varepsilon$ with probability at least $p$ on every input, then the same algorithm estimates $T_k$ to additive error $\varepsilon'$ with probability at least $p$ on every input. Consequently
--   $$\varepsilon\le\varepsilon'\ \Longrightarrow\ R^{\mathrm{na}}_{\varepsilon'}(T_k)\le R^{\mathrm{na}}_{\varepsilon}(T_k).$$
--
--   This is the monotonicity in accuracy invoked at the end of the proof of Theorem 4 (to cover $\varepsilon<\sqrt{3/N}$) and in the odd-cycle case.
--
--   **Formalization Note** In the measurable-seed model, success must be a measurable event. The larger success event $\{s:|\mathrm{run}(s)-T_k|\le\varepsilon'\}$ is measurable because the query list is measurable into the discrete $\sigma$-algebra on the countable type of query lists and the postprocessor is measurable in the seed for each fixed answer list; its probability is at least that of the $\varepsilon$-event.
-- source:
--   Zhang–Shao, Exponential Quantum–Classical Query Separations for Cyclic Forrelation (STOC 2027 submission 333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf; arXiv:2610.41694), Section 2.1, proof of Theorem 4, pp. 11–13: 'monotonicity in ε' at the end of the proof of Theorem 4, p. 13 (also used for Theorem 8, p. 15).

import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity

namespace CyclicForrelation.Even

/-- Monotonicity in accuracy: an algorithm achieving accuracy ε with success p and cost q
also achieves every coarser accuracy ε' ≥ ε with the same success and cost. -/
theorem achievable_mono_accuracy (n k : ℕ) (ε ε' : ℝ) (hεε' : ε ≤ ε') (p : ℝ) (q : ℕ)
    (h : Achievable n k ε p q) : Achievable n k ε' p q := by sorry

end CyclicForrelation.Even
