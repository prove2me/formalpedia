-- Prove2me | Theorems.hex_fc.hex_a0.Thm_QAlgorithms_Papers_Independent_Intake100_P53_eve_spectrum_core
-- name    : QAlgorithms.Papers.Independent.Intake100.P53.eve_spectrum_core
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:06:59.062695+00:00
-- url     : https://prove2.me/theorems/fca00aef-1b9d-5ed4-a753-8966480c4278
-- title:
--   Density, characteristic polynomial and entropy of the four-state mixture
-- statement:
--   For every `BinaryProductModel` $M$: `productMixture M` is a density matrix
--   (positive semidefinite trace $1$); its characteristic polynomial is
--   $\prod_{k\in\mathrm{Fin}\,4}(X-\lambda_k)$ with $\lambda_k=\texttt{mixtureSpectrum } M\,k$;
--   and its von Neumann entropy equals
--   $-\sum_k \lambda_k\log_2\lambda_k$.
-- source:
--   Heid--Luetkenhaus, arXiv:quant-ph/0608015v4, section VII, eqs. (42)--(44), pp. 7--8: spectrum and von Neumann entropy of the four-state Eve mixture, formalized in the Prove2Me milestone QAlgorithms.Papers.Independent.Intake100.P53.eve_spectrum.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem eve_spectrum_core (M : BinaryProductModel) :
    QAlgorithms.IsDensityMatrix (productMixture M) ∧
    (productMixture M).charpoly =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (mixtureSpectrum M k : ℂ)) ∧
    QAlgorithms.vnEntropy (productMixture M) =
      -(∑ k : Fin 4, mixtureSpectrum M k * Real.logb 2 (mixtureSpectrum M k)) := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end
