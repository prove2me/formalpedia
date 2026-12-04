-- Prove2me | Theorems.hex_f6.hex_46.Thm_P2M_PositivityTheory_ThKG_CayleyTransformDarboux_single_mulVec__71867cc61335
-- name    : P2M_PositivityTheory_ThKG_CayleyTransformDarboux_single_mulVec__71867cc61335
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:28.184077+00:00
-- url     : https://prove2.me/theorems/f6465491-e5ce-5096-bfe1-c41a7a0148f4
-- title:
--   P2 M Positivity Theory Th KG Cayley Transform Darboux single mul Vec  71867cc61335: P2 M Positivity Theory Th KG Cayley Transform Darboux single mul Vec  71867cc61335
-- statement:
--   The P2 M Positivity Theory Th KG Cayley Transform Darboux single mul Vec  71867cc61335 construction uses the P2 M Positivity Theory Th KG Cayley Transform Darboux single mul Vec  71867cc61335 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/EmbeddingTransposeVectorZero.lean#L154-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/EmbeddingTransposeVectorZero.lean#L154-L158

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
variable {R S R₁ S₁ : ℕ}

theorem P2M_PositivityTheory_ThKG_CayleyTransformDarboux_single_mulVec__71867cc61335 (a b : Ix R S) (v : Ix R S → ℂ) : Matrix.single a b (1 : ℂ) *ᵥ v = v b • Pi.single a 1 := by sorry

alias «PositivityTheory».«ThKG».«CayleyTransformDarboux».«single_mulVec'» := P2M_PositivityTheory_ThKG_CayleyTransformDarboux_single_mulVec__71867cc61335
