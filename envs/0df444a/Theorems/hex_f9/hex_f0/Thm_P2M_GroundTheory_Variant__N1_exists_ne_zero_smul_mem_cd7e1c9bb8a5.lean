-- Prove2me | Theorems.hex_f9.hex_f0.Thm_P2M_GroundTheory_Variant__N1_exists_ne_zero_smul_mem_cd7e1c9bb8a5
-- name    : P2M_GroundTheory_Variant__N1_exists_ne_zero_smul_mem_cd7e1c9bb8a5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:55:40.712886+00:00
-- url     : https://prove2.me/theorems/f9f0a69a-cf4b-5764-81c3-6b0a0ae669ce
-- title:
--   P2 M Ground Theory Variant  N1 exists ne zero smul mem cd7e1c9bb8a5: P2 M Ground Theory Variant  N1 exists ne zero smul mem cd7e1c9bb8a5
-- statement:
--   The P2 M Ground Theory Variant  N1 exists ne zero smul mem cd7e1c9bb8a5 construction uses the P2 M Ground Theory Variant  N1 exists ne zero smul mem cd7e1c9bb8a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/ExistsCover.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/ExistsCover.lean#L8-L38

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_c6.hex_0c.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Variant₂ GroundTheory.Variant₂.N1
open NumberField

theorem P2M_GroundTheory_Variant__N1_exists_ne_zero_smul_mem_cd7e1c9bb8a5 {K : Type} [Field K] [NumberField K] {i : ℕ}
    (L : Submodule (RingOfIntegers K) (Fin i → K))
    (hL : Submodule.span K (L : Set (Fin i → K)) = ⊤) (v : Fin i → K) :
    ∃ d : RingOfIntegers K, d ≠ 0 ∧ d • v ∈ L := by sorry

alias «GroundTheory».«Variant₂».«N1».«exists_ne_zero_smul_mem» := P2M_GroundTheory_Variant__N1_exists_ne_zero_smul_mem_cd7e1c9bb8a5
