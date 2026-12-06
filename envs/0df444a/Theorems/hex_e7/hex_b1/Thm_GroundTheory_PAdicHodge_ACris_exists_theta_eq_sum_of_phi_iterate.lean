-- Prove2me | Theorems.hex_e7.hex_b1.Thm_GroundTheory_PAdicHodge_ACris_exists_theta_eq_sum_of_phi_iterate
-- name    : GroundTheory.PAdicHodge.ACris.exists_theta_eq_sum_of_phi_iterate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:10:32.351262+00:00
-- url     : https://prove2.me/theorems/e7b15eb4-69ee-52d9-92d8-715986c178dc
-- title:
--   ACris: exists theta eq sum of phi iterate
-- statement:
--   The ACris construction uses the exists theta eq sum of phi iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisFrobFixed.lean#L202-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisFrobFixed.lean#L202-L245

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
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
variable [CharZero K]
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.exists_theta_eq_sum_of_phi_iterate {y : ACris K p} {N : ℕ} (hN : 1 ≤ N)
    (hy : (phi K p)^[N] y = y) {m : ℕ} (hm : 1 ≤ m) :
    ∃ c : ℕ → normInteger K, ∀ j : ℕ, ∃ e : normInteger K,
      (theta K p y : K) = ∑ i ∈ Finset.range m, (p : K) ^ i * ((c i : K)) ^ p ^ (N * j) +
        (p : K) ^ m * (e : K) := by sorry
