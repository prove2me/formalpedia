-- Prove2me | Theorems.hex_e8.hex_56.Thm_GlobalTheory_Core_Cls_errXS_pi_and_val
-- name    : GlobalTheory.Core.Cls.errXS_pi_and_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T22:27:57.618301+00:00
-- url     : https://prove2.me/theorems/e856083e-45a3-5fbc-a9f7-019a5217c122
-- title:
--   Cls: err XS pi and val
-- statement:
--   The Cls construction uses the err XS pi and val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ErrXSPiAndVal.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ErrXSPiAndVal.lean#L8-L21

import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTrueWith
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ErrXSPiAndVal
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Core GlobalTheory.Core.Cls NumberField IsDedekindDomain GlobalTheory.Mem.Db Formalism.L2 Formalism.L2.Ker Formalism.L2.Forms
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Cls

theorem GlobalTheory.Core.Cls.errXS_pi_and_val : ∀ (K : Ctx) (B : GlobalTheory.Mem.Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (b : CoreB K w Z), (Formalism.L2.Herm.toErrXS b.t.full.1).piG = w.px.piG ∧ (Formalism.L2.Herm.toErrXS b.t.full.1).piT = w.px.piT ∧ Formalism.L2.Host.ValLL0 (w.D Z) (TC.cf w.I w.l Z) := by sorry
