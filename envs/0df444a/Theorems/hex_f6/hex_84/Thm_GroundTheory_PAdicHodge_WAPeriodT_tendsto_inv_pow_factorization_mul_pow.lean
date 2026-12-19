-- Prove2me | Theorems.hex_f6.hex_84.Thm_GroundTheory_PAdicHodge_WAPeriodT_tendsto_inv_pow_factorization_mul_pow
-- name    : GroundTheory.PAdicHodge.WAPeriodT.tendsto_inv_pow_factorization_mul_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:04:24.819234+00:00
-- url     : https://prove2.me/theorems/f684ec5b-f981-51e1-aa10-b70fe3e2acf4
-- title:
--   WAPeriod T: tendsto inv pow factorization mul pow
-- statement:
--   The WAPeriod T construction uses the tendsto inv pow factorization mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L102-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L102-L123

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAPeriodT
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace Laurent WAEval Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)

theorem GroundTheory.PAdicHodge.WAPeriodT.tendsto_inv_pow_factorization_mul_pow {σ a : ℝ} (hσ0 : 0 < σ) (ha0 : 0 < a) (ha : a < 1)
    (k : ℕ) : Tendsto (fun N : ℕ => σ⁻¹ ^ (N + k).factorization p * a ^ N) atTop (𝓝 0) := by sorry
