-- Prove2me | Theorems.hex_df.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPermute_d85890ec72da
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPermute_d85890ec72da
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:42:52.081028+00:00
-- url     : https://prove2.me/theorems/dfcc3951-f19f-55b1-a2eb-b4971b89fd54
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B int Fl block Permute d85890ec72da: P2 M Ground Theory Heights  Heights Theorem B int Fl block Permute d85890ec72da
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B int Fl block Permute d85890ec72da construction uses the P2 M Ground Theory Heights  Heights Theorem B int Fl block Permute d85890ec72da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PDegAntisym.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PDegAntisym.lean#L23-L27

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_77.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PDegAntisym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset

theorem P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPermute_d85890ec72da (d : IndexData) (w : Fin d.f → Equiv.Perm (Fin d.N)) (H : XPoly d) :
    intFl d (RestTerms.blockPermute d.f d.N w H) = RestTerms.blockSign d.f d.N w * intFl d H := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«intFl_blockPermute» := P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPermute_d85890ec72da
