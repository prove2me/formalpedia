-- Prove2me | Theorems.hex_e6.hex_2f.Thm_GlobalTheory_AlmostEt_LevDer_exists_der_gen
-- name    : GlobalTheory.AlmostEt.LevDer.exists_der_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:30:51.027423+00:00
-- url     : https://prove2.me/theorems/e62ff99d-3aa0-564b-a1b4-598f805273a3
-- title:
--   Lev Der: exists der gen
-- statement:
--   The Lev Der construction uses the exists der gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationTowerLevelAlgebraPrescribed.lean#L81-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationTowerLevelAlgebraPrescribed.lean#L81-L112

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjectiveStatement
import Definitions.hex_7c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
variable {A S M : Type} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
  [Module Sᵐᵒᵖ M] [IsCentralScalar S M]

theorem GlobalTheory.AlmostEt.LevDer.exists_der_gen (z q : S) (μ ν : M)
    (hwd : ∀ f : Polynomial (Polynomial A), ev2 z q f = 0 → sqEv z q μ ν f = 0) :
    ∃ D : S → M, IsDerOn (Algebra.adjoin A {z, q}) D ∧ D z = μ ∧ D q = ν := by sorry
