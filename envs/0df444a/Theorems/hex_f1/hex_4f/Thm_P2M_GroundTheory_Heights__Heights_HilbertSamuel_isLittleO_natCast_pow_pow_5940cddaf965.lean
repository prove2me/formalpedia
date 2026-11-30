-- Prove2me | Theorems.hex_f1.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isLittleO_natCast_pow_pow_5940cddaf965
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isLittleO_natCast_pow_pow_5940cddaf965
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:51.854234+00:00
-- url     : https://prove2.me/theorems/f14f94ee-afcc-51c8-84ba-b2fd6abfebb7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Little O nat Cast pow pow 5940cddaf965: P2 M Ground Theory Heights  Heights Hilbert Samuel is Little O nat Cast pow pow 5940cddaf965
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Little O nat Cast pow pow 5940cddaf965 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Little O nat Cast pow pow 5940cddaf965 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L105-L107

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isLittleO_natCast_pow_pow_5940cddaf965 {p q : ℕ} (h : p < q) :
    (fun n : ℕ => (n : ℝ) ^ p) =o[atTop] fun n : ℕ => (n : ℝ) ^ q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isLittleO_natCast_pow_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isLittleO_natCast_pow_pow_5940cddaf965
