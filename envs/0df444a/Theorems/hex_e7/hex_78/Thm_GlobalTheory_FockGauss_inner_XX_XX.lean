-- Prove2me | Theorems.hex_e7.hex_78.Thm_GlobalTheory_FockGauss_inner_XX_XX
-- name    : GlobalTheory.FockGauss.inner_XX_XX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:25:25.081408+00:00
-- url     : https://prove2.me/theorems/e7783628-2734-5f45-9b61-e70df7b02243
-- title:
--   Fock Gauss: inner XX XX
-- statement:
--   The Fock Gauss construction uses the inner XX XX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L201-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L201-L212

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_14.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix MvPolynomial Filter Topology
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.FockGauss
variable {P Q : ℕ} (F : Fock (Ix P Q)) (A : Matrix (Fin P) (Fin Q) ℂ)

theorem GlobalTheory.FockGauss.inner_XX_XX (i k : Fin P) (j l : Fin Q) (f : MvPolynomial (Ix P Q) ℂ) :
    inner ℂ (F.ι (X (Sum.inl i) * (X (Sum.inr j) * f))) (F.ι (X (Sum.inl k) * (X (Sum.inr l) * f))) =
      inner ℂ (F.ι (pderiv (Sum.inr l) (pderiv (Sum.inl k) f))) (F.ι (pderiv (Sum.inr j) (pderiv (Sum.inl i) f))) +
      (if j = l then inner ℂ (F.ι (pderiv (Sum.inl k) f)) (F.ι (pderiv (Sum.inl i) f)) else 0) +
      (if i = k then inner ℂ (F.ι (pderiv (Sum.inr l) f)) (F.ι (pderiv (Sum.inr j) f)) else 0) +
      (if i = k then if j = l then inner ℂ (F.ι f) (F.ι f) else 0 else 0) := by sorry
