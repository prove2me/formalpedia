-- Prove2me | Theorems.hex_e5.hex_eb.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_eigen_of_approx
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_eigen_of_approx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:48.678656+00:00
-- url     : https://prove2.me/theorems/e5eb9ae7-0144-5a5b-894b-30695f3ea794
-- title:
--   Teich Frob: exists eigen of approx
-- statement:
--   The Teich Frob construction uses the exists eigen of approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGlue.lean#L140-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGlue.lean#L140-L188

import Mathlib
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob} {n : ℕ}

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_eigen_of_approx (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1} (N : ℕ)
    (u : ℕ → T.RobbaExt ρ)
    (hu1 : ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ K ≥ J₀, T.extNorm ρ (topRad ρ) (u J - u K) ≤ ε)
    (hu2 : ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ K ≥ J₀, T.extNorm ρ (F.radPow ρ) (u J - u K) ≤ ε)
    (hsmall : ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, T.extNorm (F.powRadius ρ) (topRad _)
      (F.extFrob ρ (u J) - T.piE (F.powRadius ρ) ^ N * T.res (F.powRadius_le_self ρ) (u J)) ≤ ε) :
    ∃ g : T.RobbaExt ρ, (∀ ε > 0, ∃ J₀, ∀ J ≥ J₀,
        T.extNorm ρ (topRad ρ) (g - u J) ≤ ε ∧ T.extNorm ρ (F.radPow ρ) (g - u J) ≤ ε) ∧
      F.extFrob ρ g = T.piE (F.powRadius ρ) ^ N * T.res (F.powRadius_le_self ρ) g := by sorry
