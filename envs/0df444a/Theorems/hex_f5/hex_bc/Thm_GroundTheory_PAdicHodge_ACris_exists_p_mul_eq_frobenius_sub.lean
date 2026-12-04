-- Prove2me | Theorems.hex_f5.hex_bc.Thm_GroundTheory_PAdicHodge_ACris_exists_p_mul_eq_frobenius_sub
-- name    : GroundTheory.PAdicHodge.ACris.exists_p_mul_eq_frobenius_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:27:31.846041+00:00
-- url     : https://prove2.me/theorems/f5bc0adb-cbbb-5c70-9057-b3bf9ee71fec
-- title:
--   ACris: exists p mul eq frobenius sub
-- statement:
--   The ACris construction uses the exists p mul eq frobenius sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaPhi.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaPhi.lean#L34-L47

import Mathlib
import Definitions.hex_b0.hex_9e.Def_GroundTheory_PAdicHodge_FontaineLemmaAInf
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_b1.hex_84.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_FontainePhiPowerSubgroups
import Definitions.hex_e0.hex_3f.Def_GroundTheory_PAdicHodge_FontaineLemmaPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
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

theorem GroundTheory.PAdicHodge.ACris.exists_p_mul_eq_frobenius_sub {ξ : AInf K p} (hξ : ξ ∈ RingHom.ker θ) :
    ∃ X : ACrisZero K p, (p : 𝔸) * (X : 𝔸) = algebraMap (AInf K p) 𝔸 (φ ξ) - p := by sorry
