-- Prove2me | Theorems.hex_db.hex_c3.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_pow_Lf
-- name    : Formalism.L2.SG.PoincareInHH.Cut.GU.pow_Lf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T12:44:28.066575+00:00
-- url     : https://prove2.me/theorems/dbc3a3ef-829d-599d-b5a9-5ff07d46f3ff
-- title:
--   GU: pow Lf
-- statement:
--   The GU construction uses the pow Lf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuCore.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuCore.lean#L63-L71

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

theorem Formalism.L2.SG.PoincareInHH.Cut.GU.pow_Lf {κ : X.B.I.Gf} (hκ : κ ∈ X.B.I.Kset) :
    ∀ m, ∀ y ∈ X.B.I.Lf, ((X.B.I.fmat κ - 1) ^ m) *ᵥ y ∈ X.B.I.Lf := by sorry
