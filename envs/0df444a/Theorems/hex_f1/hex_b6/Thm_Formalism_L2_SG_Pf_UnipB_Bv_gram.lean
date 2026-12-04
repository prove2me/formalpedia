-- Prove2me | Theorems.hex_f1.hex_b6.Thm_Formalism_L2_SG_Pf_UnipB_Bv_gram
-- name    : Formalism.L2.SG.Pf.UnipB.Bv_gram
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:14:32.526456+00:00
-- url     : https://prove2.me/theorems/f1b67c28-33a0-52e8-bd6b-8191c463ee78
-- title:
--   Unip B: Bv gram
-- statement:
--   The Unip B construction uses the Bv gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L447-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L447-L454

import Mathlib
import Definitions.hex_3d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipTool
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D)
variable (u : D.what₂.Word)
variable (v : InfinitePlace X.B.I.F)

theorem Formalism.L2.SG.Pf.UnipB.Bv_gram : (Bv X v)ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * Bv X v = JBv X v := by sorry
