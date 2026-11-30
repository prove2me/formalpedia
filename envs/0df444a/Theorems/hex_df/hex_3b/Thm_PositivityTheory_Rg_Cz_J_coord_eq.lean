-- Prove2me | Theorems.hex_df.hex_3b.Thm_PositivityTheory_Rg_Cz_J_coord_eq
-- name    : PositivityTheory.Rg.Cz.J.coord_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:48:05.27235+00:00
-- url     : https://prove2.me/theorems/df3b63ee-7990-4911-b372-8449e1f85961
-- title:
--   J: coord eq
-- statement:
--   The J construction uses the coord eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CompactUnitaryGroups/IsCompactUnitaryGroup.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CompactUnitaryGroups/IsCompactUnitaryGroup.lean#L10-L14

import Definitions.hex_be.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_ClozelCohomologicalOf
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J

theorem PositivityTheory.Rg.Cz.J.coord_eq {E : Type} [Field E] (τ : E →+* ℂ) (c : Cinf E) :
    coord τ c = if (InfinitePlace.mk τ).embedding = τ then c (InfinitePlace.mk τ)
      else starRingEnd ℂ (c (InfinitePlace.mk τ)) := by sorry
