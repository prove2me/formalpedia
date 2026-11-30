-- Prove2me | Theorems.hex_dd.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_open_14a719eed0e9
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_open_14a719eed0e9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:55.637142+00:00
-- url     : https://prove2.me/theorems/dd0a743c-e4bb-5181-93b5-26e750825903
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr open 14a719eed0e9: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr o
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr open 14a719eed0e9 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr open 14a719eed0e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L128-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L128-L134

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {X : Scheme.{0}} {ι : Type}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_open_14a719eed0e9 (Xp : ι → Scheme.{0}) (q : ∀ p, Xp p ⟶ X) {U U' : X.Opens}
    (hU : U = U') {G : Scheme.{0}} (t : G ⟶ U) (t' : G ⟶ U') (ht : t ≫ U.ι = t' ≫ U'.ι)
    (r : ∀ p, G ⟶ Xp p) (h : ∀ p, t ≫ U.ι = r p ≫ q p) (h' : ∀ p, t' ≫ U'.ι = r p ≫ q p) :
    GlueFrame U Xp q t r h ↔ GlueFrame U' Xp q t' r h' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«GlueFrame».«congr_open» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_open_14a719eed0e9
