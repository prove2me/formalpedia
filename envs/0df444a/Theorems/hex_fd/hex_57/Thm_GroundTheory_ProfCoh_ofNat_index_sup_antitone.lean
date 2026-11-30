-- Prove2me | Theorems.hex_fd.hex_57.Thm_GroundTheory_ProfCoh_ofNat_index_sup_antitone
-- name    : GroundTheory.ProfCoh.ofNat_index_sup_antitone
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T23:50:54.674037+00:00
-- url     : https://prove2.me/theorems/fd575487-ac51-42a3-8a22-a51d5c9e217e
-- title:
--   Prof Coh: of Nat index sup antitone
-- statement:
--   The Prof Coh construction uses the of Nat index sup antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/OfNatRelIndexSupAntitone.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/OfNatRelIndexSupAntitone.lean#L79-L84

import Mathlib
import Definitions.hex_02.hex_a0.Def_GroundTheory_ProfiniteCohomology_OpenNormal
import Definitions.hex_9f.hex_8c.Def_GroundTheory_ProfiniteCohomology_Supernatural
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Topology
variable {G : Type*} [Group G]
variable [TopologicalSpace G]
variable [IsTopologicalGroup G] [CompactSpace G]

theorem GroundTheory.ProfCoh.ofNat_index_sup_antitone (H : Subgroup G) {U V : OpenNormalSubgroup G} (h : U ≤ V) :
    Supernatural.ofNat (H ⊔ (V : Subgroup G)).index ≤
      Supernatural.ofNat (H ⊔ (U : Subgroup G)).index := by sorry
