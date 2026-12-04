-- Prove2me | Theorems.hex_f4.hex_37.Thm_GlobalTheory_CompanionTheory_LeviConj_exists_poly_proj_matrix
-- name    : GlobalTheory.CompanionTheory.LeviConj.exists_poly_proj_matrix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:28:19.31048+00:00
-- url     : https://prove2.me/theorems/f4370230-d6ca-5ead-b8cf-59ba3b90784d
-- title:
--   Levi Conj: exists poly proj matrix
-- statement:
--   The Levi Conj construction uses the exists poly proj matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L53-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L53-L81

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_06.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyOfIrreduci
import Definitions.hex_7f.hex_2c.Def_Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_RestrictRoots
import Definitions.hex_c4.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleFlagStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviConj
open Polynomial
variable {E : Type} [Field E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.LeviConj.exists_poly_proj_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) (Fin n) E) (hM : M.charpoly.Separable) (P : Matrix (Fin n) ι E)
    (C : Matrix ι ι E) (hC : M * P = P * C) :
    ∃ p : E[X], aeval M p * P = P ∧ ∃ B : Matrix ι (Fin n) E, aeval M p = P * B := by sorry
