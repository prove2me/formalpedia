-- Prove2me | Theorems.hex_df.hex_71.Thm_PositivityTheory_Rg_Cz_J_fr_herm
-- name    : PositivityTheory.Rg.Cz.J.fr_herm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:37:05.377363+00:00
-- url     : https://prove2.me/theorems/df71531b-32bd-56f5-bb63-b402be5f270b
-- title:
--   J: fr herm
-- statement:
--   The J construction uses the fr herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/FrameExistence/FrameHolds.lean#L94-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/FrameExistence/FrameHolds.lean#L94-L94

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_5d.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_FrameExistence_FrameHolds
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
open PositivityTheory.Rg.Cz
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem PositivityTheory.Rg.Cz.J.fr_herm (x : InfinitePlace E × Fin a × Fin a) : (fr x).1ᴴ = (fr x).1 := by sorry
