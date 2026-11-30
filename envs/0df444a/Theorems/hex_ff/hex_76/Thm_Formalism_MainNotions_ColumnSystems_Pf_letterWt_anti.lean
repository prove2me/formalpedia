-- Prove2me | Theorems.hex_ff.hex_76.Thm_Formalism_MainNotions_ColumnSystems_Pf_letterWt_anti
-- name    : Formalism.MainNotions.ColumnSystems.Pf.letterWt_anti
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:13:55.244818+00:00
-- url     : https://prove2.me/theorems/ff761fe3-b690-5c08-b621-c56fd5bd742c
-- title:
--   Pf: letter Wt anti
-- statement:
--   The Pf construction uses the letter Wt anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/DualLat.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/DualLat.lean#L22-L40

import Definitions.hex_80.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_DualFlatOf
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_ac.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_DualLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model

theorem Formalism.MainNotions.ColumnSystems.Pf.letterWt_anti (m d : ℕ) (vec : Bool) : Antitone (letterWt m d vec) := by sorry
