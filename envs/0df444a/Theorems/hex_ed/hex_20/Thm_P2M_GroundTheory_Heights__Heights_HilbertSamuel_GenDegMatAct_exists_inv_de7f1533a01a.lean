-- Prove2me | Theorems.hex_ed.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_exists_inv_de7f1533a01a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_exists_inv_de7f1533a01a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:49.24663+00:00
-- url     : https://prove2.me/theorems/ed20637b-37f8-5869-9d2a-9d6efdaa2d56
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act exists inv de7f1533a01a: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act exists inv de7f1533a01a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act exists inv de7f1533a01a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act exists inv de7f1533a01a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L33-L37

import Mathlib
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_2c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegMatAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegMatAct
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_exists_inv_de7f1533a01a [DecidableEq J] {B : Matrix J J ℚ} (hB : IsInvMat B) : ∃ B' : Matrix J J ℚ, B * B' = 1 ∧ B' * B = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenDegMatAct».«exists_inv» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_exists_inv_de7f1533a01a
