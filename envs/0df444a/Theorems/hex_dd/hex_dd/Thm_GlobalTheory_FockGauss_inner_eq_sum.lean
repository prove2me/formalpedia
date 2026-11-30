-- Prove2me | Theorems.hex_dd.hex_dd.Thm_GlobalTheory_FockGauss_inner_eq_sum
-- name    : GlobalTheory.FockGauss.inner_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:25:24.088074+00:00
-- url     : https://prove2.me/theorems/dddde861-a2dd-5366-8b67-637185b16960
-- title:
--   Fock Gauss: inner eq sum
-- statement:
--   The Fock Gauss construction uses the inner eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L126-L133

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
variable {σ : Type} [DecidableEq σ] (F : Fock σ)

theorem GlobalTheory.FockGauss.inner_eq_sum (f g : MvPolynomial σ ℂ) :
    inner ℂ (F.ι f) (F.ι g) =
      ∑ α ∈ f.support, (starRingEnd ℂ) (coeff α f) * ((GlobalTheory.FockSeq.mfact α : ℂ) * coeff α g) := by sorry
