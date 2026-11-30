-- Prove2me | Theorems.hex_f3.hex_b6.Thm_GlobalTheory_AlmostEt_LevDer_sq_inr
-- name    : GlobalTheory.AlmostEt.LevDer.sq_inr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:30:56.177316+00:00
-- url     : https://prove2.me/theorems/f3b637c9-5b31-5585-934b-44a04510aa09
-- title:
--   Lev Der: sq inr
-- statement:
--   The Lev Der construction uses the sq inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationTowerLevelAlgebraPrescribed.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationTowerLevelAlgebraPrescribed.lean#L22-L23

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
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
variable {A S M : Type} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
  [Module Sᵐᵒᵖ M] [IsCentralScalar S M]

theorem GlobalTheory.AlmostEt.LevDer.sq_inr (m : M) : (inr m : TrivSqZeroExt S M) ^ 2 = 0 := by sorry
