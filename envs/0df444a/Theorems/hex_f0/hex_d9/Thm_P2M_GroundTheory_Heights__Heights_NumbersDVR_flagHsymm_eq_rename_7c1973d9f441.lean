-- Prove2me | Theorems.hex_f0.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_eq_rename_7c1973d9f441
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_eq_rename_7c1973d9f441
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:52:55.280321+00:00
-- url     : https://prove2.me/theorems/f0d9a474-f327-4462-bcca-e794dd017ce3
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Hsymm eq rename 7c1973d9f441: P2 M Ground Theory Heights  Heights Numbers DVR flag Hsymm eq rename 7c1973d9f441
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Hsymm eq rename 7c1973d9f441 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Hsymm eq rename 7c1973d9f441 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L99-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L99-L112

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_eq_rename_7c1973d9f441 (N n : ℕ) : ∀ (k : ℕ) (hk : k ≤ N) (c : ℕ),
    flagHsymm N n k c = rename (fun i : Fin k => Fin.castAdd n (Fin.castLE hk i)) (hsymm (Fin k) ℤ c)
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagHsymm_eq_rename» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_eq_rename_7c1973d9f441
