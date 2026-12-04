-- Prove2me | Theorems.hex_f7.hex_9d.Thm_GroundTheory_PAdicHodge_WABridge_pow_mul_iota_eq
-- name    : GroundTheory.PAdicHodge.WABridge.pow_mul_iota_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:22:59.294172+00:00
-- url     : https://prove2.me/theorems/f79ddb6e-069a-5c5f-a7b5-a02e54c5aaa8
-- title:
--   WABridge: pow mul iota eq
-- statement:
--   The WABridge construction uses the pow mul iota eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeCris.lean#L244-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeCris.lean#L244-L301

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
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
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}
set_option maxHeartbeats 1000000

theorem GroundTheory.PAdicHodge.WABridge.pow_mul_iota_eq (hρ : (p : ℝ)⁻¹ < ρ) {w : (𝓣).RobbaExt ρ} {c : ACris ℂ_[p] p} (j : ℕ)
    (s : ℕ → 𝔸)
    (hs : ∀ N : ℕ, (𝓣).extNorm ρ (inversePRadius p hρ) (w - awayToExt p ρ (s N)) ≤ (p : ℝ) ^ (-(N : ℤ)))
    (hmem : ∀ N, (p : 𝔸) ^ j * s N ∈ ACrisZero ℂ_[p] p)
    (hc : ∀ N, ∃ d : ACris ℂ_[p] p,
      c - algebraMap (ACrisZero ℂ_[p] p) (ACris ℂ_[p] p) ⟨_, hmem N⟩ = (p : ACris ℂ_[p] p) ^ N * d) :
    (p : 𝔹) ^ j * iota p hρ w = ACris.iota ℂ_[p] p c := by sorry
