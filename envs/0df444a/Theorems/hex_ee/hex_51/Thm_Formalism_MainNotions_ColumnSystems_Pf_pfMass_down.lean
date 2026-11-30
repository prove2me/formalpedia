-- Prove2me | Theorems.hex_ee.hex_51.Thm_Formalism_MainNotions_ColumnSystems_Pf_pfMass_down
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pfMass_down
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:11:44.393426+00:00
-- url     : https://prove2.me/theorems/ee51766a-219f-5910-aa63-06dcb9b38265
-- title:
--   Pf: pf Mass down
-- statement:
--   The Pf construction uses the pf Mass down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairFacts.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairFacts.lean#L26-L33

import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.pfMass_down {r : ℕ} {nu mu : Fin r → ℤ} {g : ℕ} (h : Strip nu mu g) : pfMass mu ≤ pfMass nu + g := by sorry
