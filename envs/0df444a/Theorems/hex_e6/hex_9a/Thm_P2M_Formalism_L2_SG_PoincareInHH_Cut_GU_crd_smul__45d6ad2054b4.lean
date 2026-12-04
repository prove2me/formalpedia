-- Prove2me | Theorems.hex_e6.hex_9a.Thm_P2M_Formalism_L2_SG_PoincareInHH_Cut_GU_crd_smul__45d6ad2054b4
-- name    : P2M_Formalism_L2_SG_PoincareInHH_Cut_GU_crd_smul__45d6ad2054b4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:46:03.452177+00:00
-- url     : https://prove2.me/theorems/e69a2cdb-35c3-5691-bc41-1ffd0da6cd3f
-- title:
--   P2 M Formalism L2 SG Poincare In HH Cut GU crd smul  45d6ad2054b4: P2 M Formalism L2 SG Poincare In HH Cut GU crd smul  45d6ad2054b4
-- statement:
--   The P2 M Formalism L2 SG Poincare In HH Cut GU crd smul  45d6ad2054b4 construction uses the P2 M Formalism L2 SG Poincare In HH Cut GU crd smul  45d6ad2054b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuGlob.lean#L228-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuGlob.lean#L228-L230

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_60.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLatOfLattice
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_69.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_PoincareInHH_Cut_GU_crd_smul__45d6ad2054b4 (a : D.host.E) (v : (VS D).V) : X.crd (a • v) = X.ιE.symm a • X.crd v := by sorry

alias «Formalism».«L2».«SG».«PoincareInHH».«Cut».«GU».«crd_smul'» := P2M_Formalism_L2_SG_PoincareInHH_Cut_GU_crd_smul__45d6ad2054b4
