-- Prove2me | Theorems.hex_ff.hex_b8.Thm_QAlgorithms_Papers_Independent_Intake100_P53_reverse_reconciliation_core
-- name    : QAlgorithms.Papers.Independent.Intake100.P53.reverse_reconciliation_core
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:45:25.79482+00:00
-- url     : https://prove2.me/theorems/ffb88099-07d2-555b-8ac3-af4fe82fc149
-- title:
--   Unitary equivalence, spectrum and entropy core of reverse reconciliation
-- statement:
--   For every `BinaryProductModel` $M$: the two reverse-reconciliation matrices are
--   unitarily equivalent; each has characteristic polynomial
--   $X^2\prod_{k\in\mathrm{Fin}\,2}(X-\varepsilon_k)$ with
--   $\varepsilon_k=\texttt{conditionalSpectrum } M.p\,M.e\,k$; their von Neumann entropies
--   agree and equal $-\sum_k \varepsilon_k\log_2\varepsilon_k$; and `productHolevoRR M`
--   equals $S(\texttt{productMixture } M)-S(\texttt{productRR } M\ \mathrm{false})$.
-- source:
--   Heid--Luetkenhaus, arXiv:quant-ph/0608015v4, section VII B, eqs. (50)--(53), p. 8: reverse-reconciliation conditional states, unitary equivalence, conditional spectrum/entropy and Holevo formula; Prove2Me milestone QAlgorithms.Papers.Independent.Intake100.P53.reverse_reconciliation.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem reverse_reconciliation_core (M : BinaryProductModel) :
    (∃ U : Matrix.unitaryGroup (Bool × Bool) ℂ,
      productRR M false = (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        productRR M true * (U : Matrix (Bool × Bool) (Bool × Bool) ℂ).conjTranspose) ∧
    (∀ j, (productRR M j).charpoly = Polynomial.X ^ 2 *
      ∏ k : Fin 2, (Polynomial.X - Polynomial.C (conditionalSpectrum M.p M.e k : ℂ))) ∧
    QAlgorithms.vnEntropy (productRR M false) = QAlgorithms.vnEntropy (productRR M true) ∧
    QAlgorithms.vnEntropy (productRR M false) =
      -(∑ k : Fin 2, conditionalSpectrum M.p M.e k * Real.logb 2 (conditionalSpectrum M.p M.e k)) ∧
    productHolevoRR M = QAlgorithms.vnEntropy (productMixture M) -
      QAlgorithms.vnEntropy (productRR M false) := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end
