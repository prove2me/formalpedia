-- Prove2me | Theorems.hex_df.hex_f5.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_conv
-- name    : Formalism.L2.SG.PoincareInHH.Cut.ph_conv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:34:57.932691+00:00
-- url     : https://prove2.me/theorems/dff52afe-9de6-5123-9a58-bfd377240ed1
-- title:
--   Cut: ph conv
-- statement:
--   The Cut construction uses the ph conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L667-L689
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L667-L689

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.PoincareInHH.Cut.ph_conv (hK : X.LevelSubgroupCharacter) (hWD : PhWellDef X u hK) (β : X.B.I.Ginf → ℂ)
    (hβ : ∀ x, Integrable (fun z => β z • X.Wu u (x * z)) (Formalism.L2.SG.ProjRows.muInf X.B.I) ∧
      ∫ z, β z • X.Wu u (x * z) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) = X.Wu u x)
    (T : Cu X u hK) (y : X.B.I.GA) :
    ∫ z, β z * Ph X u hK T (y * (z, 1)) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) = Ph X u hK T y := by sorry
