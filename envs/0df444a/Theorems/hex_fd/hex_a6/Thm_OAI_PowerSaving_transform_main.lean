-- Prove2me | Theorems.hex_fd.hex_a6.Thm_OAI_PowerSaving_transform_main
-- name    : OAI.PowerSaving.transform_main
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T16:33:27.417629+00:00
-- url     : https://prove2.me/theorems/fda6b7d0-16cc-541f-aeff-e04a882d8841
-- title:
--   Theorem 1.1 and Corollary 1.2 — exact DFT at every length with a power saving in the logarithm
-- statement:
--   OpenAI, p. 2: “**Theorem 1.1.** There is a single deterministic algorithm which, for every positive integer $n$ and every $x \in \mathbb{C}^n$, computes $F_n x$ exactly. In the model above, including scalar preparation, schedule construction, and index work, its running time is $O\big(n(\log n)^{\theta}(\log\log n)^{4-\theta}\big)$ (1.2) as $n \to \infty$. It suffices to supply the specified root $\zeta_{D_*}$ for an explicitly computable integer $D_* < 1024n^3$.”
--
--   OpenAI, p. 2: “**Corollary 1.2.** In the same model, the transform is computable at every length in $O\big(n(\log n)^{1-10^{-13}}\big) = o(n \log n)$ time.”
--
--   The statement `DFTGoal`: there are a program `order`, a program `solve` and a function $W : \mathbb{N} \to \mathbb{N}$ such that `DFTProgram order solve W` and `TimeBounds W` hold, in the machine of the bundle `Def_UniformFourier`. The two programs and $W$ are fixed before $n$ and $x$.
--
--   - **Correctness and resources.** There is a constant $c$ such that for every $n \ge 1$, writing $C = (n+2)^c$: $W(n) + 10(n+2) \le C$; the run of `order` on $n$ is valid, has peak at most $C$, and returns $D$ with $0 < D < 1024n^3$ and $D \le C$; and for every $x \in \mathbb{C}^n$ the run of `solve` on $n$, the root $\zeta_D = e^{2\pi i/D}$ and $x$ is valid (no inversion of $0$), has peak at most $C$, satisfies (work of `order`) $+\,1 +$ (work of `solve`) $\le W(n)$, and returns exactly the array with entries $\sum_{0 \le k < n} e^{2\pi i jk/n} x_k$.
--   - **Running time.** As $n \to \infty$, $W(n) = O\big(n(\ln n)^{\theta}(\ln\ln n)^{4-\theta}\big)$, $W(n) = O\big(n(\ln n)^{1-10^{-13}}\big)$ and $W(n) = o(n\ln n)$, with $\theta = \ln\lambda/\ln m$, $m = 10^6$, $\lambda = m - 6871402692000000/2^{71}$.
--   - Neither program may multiply a left-tagged value by a right-tagged one; the input $x$ is left-tagged. Nothing is required at $n = 0$.
--
--   The same $W$ and programs give both Theorem 1.1's bound and Corollary 1.2's.
--
--   *Formalization note.* The machine of the bundle `Def_UniformFourier` is narrower than the paper's description in two ways: it has no instruction writing a single cell of an existing array at unit cost (arrays are made only by constructions that charge at least their length), and its word operations are only sum, truncated difference, product, quotient, remainder and less-than.
-- source:
--   OpenAI, An explicit power saving for the exact discrete Fourier transform, OpenAI Math Release preprint, September 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-explicit-power-saving-for-the-exact-discrete-Fourier-transform-September-25-2026/main.pdf, p. 2, Theorem 1.1 and Corollary 1.2; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniformFourier.lean (result family 130), Apache License 2.0

import Definitions.hex_78.hex_91.Def_UniformFourier

namespace OAI.PowerSaving

theorem transform_main : DFTGoal := by
  sorry

end OAI.PowerSaving
