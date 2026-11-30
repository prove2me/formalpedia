-- Prove2me | Theorems.hex_e4.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_logJ_eq_of_isAdicSum
-- name    : GroundTheory.PAdicHodge.ACris.logJ_eq_of_isAdicSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:45.792325+00:00
-- url     : https://prove2.me/theorems/e4f4ab17-9cf6-4326-b2b7-4535bc5c9b94
-- title:
--   ACris: log J eq of is Adic Sum
-- statement:
--   The ACris construction uses the log J eq of is Adic Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L105-L107

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
local notation "𝔭₀" => Ideal.span {(p : ACrisZero K p)}

theorem GroundTheory.PAdicHodge.ACris.logJ_eq_of_isAdicSum {x : AInf K p} {hx : x ∈ pdIdeal K p} {s : ACris K p}
    (hs : IsAdicSum 𝔭 (logTermJA hx) s) : logJ hx = s := by sorry
