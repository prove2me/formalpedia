-- Prove2me | Theorems.hex_f6.hex_6c.Thm_GroundTheory_Automorphic_Reduction_chain_sub_ge
-- name    : GroundTheory.Automorphic.Reduction.chain_sub_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:46:59.703475+00:00
-- url     : https://prove2.me/theorems/f66ce1b7-7e82-5eec-8296-04ff1810748e
-- title:
--   Reduction: chain sub ge
-- statement:
--   The Reduction construction uses the chain sub ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeTorus.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeTorus.lean#L14-L26

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Finset Real
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction
variable {m : ℕ} {x : Fin (m + 1) → ℝ} {L : ℝ}

theorem GroundTheory.Automorphic.Reduction.chain_sub_ge (hx : ∀ l : Fin m, L ≤ x l.castSucc - x l.succ) :
    ∀ k : ℕ, ∀ i : Fin (m + 1), ∀ hk : (i : ℕ) + k < m + 1,
      (k : ℝ) * min L 0 ≤ x i - x ⟨i + k, hk⟩
  := by sorry
