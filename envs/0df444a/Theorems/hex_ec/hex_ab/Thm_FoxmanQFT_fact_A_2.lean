-- Prove2me | Theorems.hex_ec.hex_ab.Thm_FoxmanQFT_fact_A_2
-- name    : FoxmanQFT.fact_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:57.850639+00:00
-- url     : https://prove2.me/theorems/ecab7e9d-e3f6-545f-ab2b-d8a1c92538d7
-- title:
--   Fact A.2 — column sums of a perturbed identity
-- statement:
--   If $\|G-I\|_\infty\le\varepsilon$ for a $d\times d$ complex matrix $G$, then in every column of $G-I$ the sum of the moduli of the entries is at most $\varepsilon\sqrt d$:
--   $$\sum_i|(G-I)_{ij}|\le\varepsilon\sqrt d\quad\text{for every }j.$$
--
--   Differences from the source:
--   - encoding: a matrix of dimension d → a matrix indexed by a finite type of cardinality d; reason: same objects
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Fact A.2, p. 53

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

namespace FoxmanQFT

/-- Fact A.2 (arXiv:2605.05337v2, p. 53): if `‖G - I‖_∞ ≤ ε`, then in every column of `G - I` the
sum of the magnitudes of the entries is at most `ε √d`, `d` the dimension. -/
theorem fact_A_2 {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (ε : ℝ)
    (hG : QAlgorithms.specNorm (G - 1) ≤ ε) :
    ∀ j : ι, ∑ i : ι, ‖(G - 1) i j‖ ≤ ε * Real.sqrt (Fintype.card ι) := by sorry

end FoxmanQFT
