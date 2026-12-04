-- Prove2me | Theorems.hex_e1.hex_e7.Thm_P2M_GroundTheory_PAdicHodge_WAEval_mult__Ext_pow_mul_8a254b32be76
-- name    : P2M_GroundTheory_PAdicHodge_WAEval_mult__Ext_pow_mul_8a254b32be76
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:08:56.688704+00:00
-- url     : https://prove2.me/theorems/e1e7e7e3-54ce-53db-be52-53935e020246
-- title:
--   P2 M Ground Theory PAdic Hodge WAEval mult  Ext pow mul 8a254b32be76: P2 M Ground Theory PAdic Hodge WAEval mult  Ext pow mul 8a254b32be76
-- statement:
--   The P2 M Ground Theory PAdic Hodge WAEval mult  Ext pow mul 8a254b32be76 construction uses the P2 M Ground Theory PAdic Hodge WAEval mult  Ext pow mul 8a254b32be76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L416-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L416-L427

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAEval
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace IsPerfectoidField Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔍" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}

theorem P2M_GroundTheory_PAdicHodge_WAEval_mult__Ext_pow_mul_8a254b32be76 (hρ : (p : ℝ)⁻¹ < ρ) (m : ℕ) {y : (𝓣).RobbaExt ρ} (hy : y ≠ 0) :
    (𝓣).mult ((𝓣).ξExt (xi p) ρ ^ m * y) ((𝓣).ptRad (xi p)) =
      m + (𝓣).mult y ((𝓣).ptRad (xi p)) := by sorry

alias «GroundTheory».«PAdicHodge».«WAEval».«mult_ξExt_pow_mul» := P2M_GroundTheory_PAdicHodge_WAEval_mult__Ext_pow_mul_8a254b32be76
