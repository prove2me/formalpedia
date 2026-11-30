-- Prove2me | Theorems.hex_e2.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_matAct_one_e1dac71caf43
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_matAct_one_e1dac71caf43
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:45.788158+00:00
-- url     : https://prove2.me/theorems/e270811a-3bb4-465d-a4f2-6f644109e859
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mat Act one e1dac71caf43: P2 M Ground Theory Heights  Heights Hilbert Samuel mat Act one e1dac71caf43
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mat Act one e1dac71caf43 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mat Act one e1dac71caf43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsHSMTransport.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsHSMTransport.lean#L14-L19

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_matAct_one_e1dac71caf43 {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J] [DecidableEq J] (x : J → Ω) :
    matAct (1 : Matrix J J ℚ) x = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«matAct_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_matAct_one_e1dac71caf43
