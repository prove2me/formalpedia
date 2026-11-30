-- Prove2me | Theorems.hex_f8.hex_be.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_curveToPoint_algebraMap_ae95b253b532
-- name    : P2M_GroundTheory_Heights__Heights_NormalModelPlace_curveToPoint_algebraMap_ae95b253b532
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:07.90513+00:00
-- url     : https://prove2.me/theorems/f8beb931-6e29-5434-a810-241ae7743a60
-- title:
--   P2 M Ground Theory Heights  Heights Normal Model Place curve To Point algebra Map ae95b253b532: P2 M Ground Theory Heights  Heights Normal Model Place curve To Point algebra Map ae95b253b532
-- statement:
--   The P2 M Ground Theory Heights  Heights Normal Model Place curve To Point algebra Map ae95b253b532 construction uses the P2 M Ground Theory Heights  Heights Normal Model Place curve To Point algebra Map ae95b253b532 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L76-L82

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace
variable {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} (M : IndefiniteRowSideFullHecke.ComplexSets.NormalModel J) (w : Fin n ⊕ Fin M.m → ℂ)

theorem P2M_GroundTheory_Heights__Heights_NormalModelPlace_curveToPoint_algebraMap_ae95b253b532 (f : MvPolynomial (Fin n) ℂ) :
    curveToPoint M w (algebraMap _ (curveLocalRing J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w)) f) =
      algebraMap (MvPolynomial (Fin n ⊕ Fin M.m) ℂ) (pointLocalRing M.ideal w) (rename Sum.inl f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NormalModelPlace».«curveToPoint_algebraMap» := P2M_GroundTheory_Heights__Heights_NormalModelPlace_curveToPoint_algebraMap_ae95b253b532
