-- Prove2me | Theorems.hex_fc.hex_4c.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_flag
-- name    : Formalism.L2.SG.PoincareInHH.Cut.GU.flag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:12:08.708138+00:00
-- url     : https://prove2.me/theorems/fc4c85c0-7129-5d4e-adb7-1ed1ddd353be
-- title:
--   GU: flag
-- statement:
--   The GU construction uses the flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuCore.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuCore.lean#L33-L42

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_ac.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.PoincareInHH.Cut.GU.flag {κ : X.B.I.Gf} (hκ : κ ∈ X.K2) :
    ∀ m, m ≤ D.R.k → ∀ w ∈ Gm X m, ((X.B.I.fmat κ - 1) ^ m) *ᵥ w ∈ Gm X 0 := by sorry
