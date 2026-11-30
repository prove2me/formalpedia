-- Prove2me | Theorems.hex_e7.hex_2e.Thm_GroundTheory_PAdicHodge_one_add_qBdR
-- name    : GroundTheory.PAdicHodge.one_add_qBdR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:52:41.153766+00:00
-- url     : https://prove2.me/theorems/e72e7063-2f52-4252-a9b9-b02a1feb98de
-- title:
--   PAdic Hodge: one add q Bd R
-- statement:
--   The PAdic Hodge construction uses the one add q Bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BStPeriod.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BStPeriod.lean#L73-L76

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
omit hp

theorem GroundTheory.PAdicHodge.one_add_qBdR [Fact p.Prime] :
    1 + qBdR (p := p) = algebraMap ℚ 𝔹 (p : ℚ)⁻¹ * wittToBDeRhamPlus 𝒪 p (teichmuller p (pFlat p)) := by sorry
