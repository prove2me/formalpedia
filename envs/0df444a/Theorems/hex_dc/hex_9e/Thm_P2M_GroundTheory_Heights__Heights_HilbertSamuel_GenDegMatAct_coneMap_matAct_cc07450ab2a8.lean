-- Prove2me | Theorems.hex_dc.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_coneMap_matAct_cc07450ab2a8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_coneMap_matAct_cc07450ab2a8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:48.314713+00:00
-- url     : https://prove2.me/theorems/dc9e69c2-ba8d-59de-baf6-4b309bd3b312
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act cone Map mat Act cc07450ab2a8: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act cone Map mat Act cc07450ab2a8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act cone Map mat Act cc07450ab2a8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act cone Map mat Act cc07450ab2a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L57-L61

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
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_coneMap_matAct_cc07450ab2a8 (B : Matrix J J ℚ) (x : J → Ω) :
    coneMap ℚ (matAct B x) = (coneMap ℚ x).comp (linSubst B) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenDegMatAct».«coneMap_matAct» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_coneMap_matAct_cc07450ab2a8
