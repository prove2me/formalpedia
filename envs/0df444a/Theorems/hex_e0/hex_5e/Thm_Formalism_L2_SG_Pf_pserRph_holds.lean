-- Prove2me | Theorems.hex_e0.hex_5e.Thm_Formalism_L2_SG_Pf_pserRph_holds
-- name    : Formalism.L2.SG.Pf.pserRph_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:01:03.800234+00:00
-- url     : https://prove2.me/theorems/e05e4b69-80f4-5eb1-a888-25c428b7e177
-- title:
--   Pf: pser Rph holds
-- statement:
--   The Pf construction uses the pser Rph holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHLeaf.lean#L385-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHLeaf.lean#L385-L483

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D)
open MeasureTheory Formalism.MainNotions.LeviCoordinates
open scoped ENNReal
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.pserRph_holds (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter) : PserRph X u hK := by sorry
