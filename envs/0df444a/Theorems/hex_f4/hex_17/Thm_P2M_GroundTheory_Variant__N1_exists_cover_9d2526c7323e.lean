-- Prove2me | Theorems.hex_f4.hex_17.Thm_P2M_GroundTheory_Variant__N1_exists_cover_9d2526c7323e
-- name    : P2M_GroundTheory_Variant__N1_exists_cover_9d2526c7323e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:18.207704+00:00
-- url     : https://prove2.me/theorems/f4174f80-40fd-463c-933f-999377939e78
-- title:
--   P2 M Ground Theory Variant  N1 exists cover 9d2526c7323e: P2 M Ground Theory Variant  N1 exists cover 9d2526c7323e
-- statement:
--   The P2 M Ground Theory Variant  N1 exists cover 9d2526c7323e construction uses the P2 M Ground Theory Variant  N1 exists cover 9d2526c7323e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/ExistsCover.lean#L40-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/ExistsCover.lean#L40-L119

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

theorem P2M_GroundTheory_Variant__N1_exists_cover_9d2526c7323e {K : Type} [Field K] [NumberField K] {i : ℕ}
    {F X : GroundTheory.Heights₂.Heights.HermLattice K i} :
    X.lattice < F.lattice →
      ∃ w ∈ F.lattice,
        w ∉ X.lattice ∧
          ∀ (N : Submodule (NumberField.RingOfIntegers K) (Fin i → K)),
            X.lattice ≤ N →
              N ≤ X.lattice ⊔ NumberField.RingOfIntegers K ∙ w →
                N = X.lattice ∨ N = X.lattice ⊔ NumberField.RingOfIntegers K ∙ w := by sorry

alias «GroundTheory».«Variant₂».«N1».«exists_cover» := P2M_GroundTheory_Variant__N1_exists_cover_9d2526c7323e
