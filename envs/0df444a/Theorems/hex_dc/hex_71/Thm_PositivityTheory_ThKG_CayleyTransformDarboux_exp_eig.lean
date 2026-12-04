-- Prove2me | Theorems.hex_dc.hex_71.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_exp_eig
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.exp_eig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:14:02.225719+00:00
-- url     : https://prove2.me/theorems/dc71735b-1b56-5f9b-8e18-547985674583
-- title:
--   Cayley Transform Darboux: exp eig
-- statement:
--   The Cayley Transform Darboux construction uses the exp eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/EmbeddingTransposeVectorZero.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/EmbeddingTransposeVectorZero.lean#L38-L46

import Definitions.hex_97.hex_7b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_PiInfUnitNe
import Definitions.hex_80.hex_2c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_EmbeddingTransposeVectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open FockH1Action (Mat Ix sameBlock posC)
open Formalism.BasicNotions.TH (upq Jm)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem PositivityTheory.ThKG.CayleyTransformDarboux.exp_eig {A : Matrix I I ℂ} {v : I → ℂ} {c : ℂ} (h : A *ᵥ v = c • v) : NormedSpace.exp A *ᵥ v = Complex.exp c • v := by sorry
