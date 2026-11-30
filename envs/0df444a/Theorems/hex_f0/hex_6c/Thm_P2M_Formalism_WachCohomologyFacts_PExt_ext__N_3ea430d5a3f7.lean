-- Prove2me | Theorems.hex_f0.hex_6c.Thm_P2M_Formalism_WachCohomologyFacts_PExt_ext__N_3ea430d5a3f7
-- name    : P2M_Formalism_WachCohomologyFacts_PExt_ext__N_3ea430d5a3f7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:54:27.343402+00:00
-- url     : https://prove2.me/theorems/f06ca46d-5c00-4cf3-ade2-f1e7bfb9442f
-- title:
--   P2 M Formalism Wach Cohomology Facts PExt ext  N 3ea430d5a3f7: P2 M Formalism Wach Cohomology Facts PExt ext  N 3ea430d5a3f7
-- statement:
--   The P2 M Formalism Wach Cohomology Facts PExt ext  N 3ea430d5a3f7 construction uses the P2 M Formalism Wach Cohomology Facts PExt ext  N 3ea430d5a3f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/CocycleComponentRelation.lean#L43-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/CocycleComponentRelation.lean#L43-L62

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.PExt
open Formalism.WachCohomologyFacts
variable {O A AA : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing AA] [Algebra O AA]
  [Algebra A AA] [IsScalarTower O A AA]
variable {V : Type} [AddCommGroup V] [Module AA V] [Module A V] [IsScalarTower A AA V]
  [Module O V] [IsScalarTower O AA V]
variable {B : Base O A} {E : Amb B AA} {n : ℕ} (W : WachDatum E n V)
variable {W}

theorem P2M_Formalism_WachCohomologyFacts_PExt_ext__N_3ea430d5a3f7 {z : ZMod n → V} (hz : ∀ j, ∃ m ∈ W.N j, z j = B.X • m) (i : ZMod n) (p : V × AA) :
    p ∈ NN W i ↔ extMap (W.γ i) E.γ (z i) p ∈ NN W i := by sorry

alias «Formalism».«WachCohomologyFacts».«PExt».«ext_γN» := P2M_Formalism_WachCohomologyFacts_PExt_ext__N_3ea430d5a3f7
