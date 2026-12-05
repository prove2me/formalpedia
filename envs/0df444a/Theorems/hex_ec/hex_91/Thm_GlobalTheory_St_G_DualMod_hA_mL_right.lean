-- Prove2me | Theorems.hex_ec.hex_91.Thm_GlobalTheory_St_G_DualMod_hA_mL_right
-- name    : GlobalTheory.St.G.DualMod.hA_mL_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:17:07.710602+00:00
-- url     : https://prove2.me/theorems/ec911298-2ba6-5af4-b2aa-a2661e425801
-- title:
--   Dual Mod: h A m L right
-- statement:
--   The Dual Mod construction uses the h A m L right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportedTypeVectorsDualModLevel.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportedTypeVectorsDualModLevel.lean#L64-L74

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_ff.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedTypeVectorsDualModLevel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.DualMod
open Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst)

theorem GlobalTheory.St.G.DualMod.hA_mL_right {g : ℕ} {m y : VA I} (hm : m ∈ mL I g) (hy : y ∈ I.Lf) : ZMod' I g (hA I y m) := by sorry
