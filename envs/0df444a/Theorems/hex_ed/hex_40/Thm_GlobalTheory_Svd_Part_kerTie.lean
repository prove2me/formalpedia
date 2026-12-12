-- Prove2me | Theorems.hex_ed.hex_40.Thm_GlobalTheory_Svd_Part_kerTie
-- name    : GlobalTheory.Svd.Part.kerTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:18:05.414262+00:00
-- url     : https://prove2.me/theorems/ed40265a-c0fd-5ac1-adaf-9055cef48c5d
-- title:
--   Part: ker Tie
-- statement:
--   The Part construction uses the ker Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KerTie.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KerTie.lean#L10-L22

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_41.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerEntTiedTrueEnt
import Definitions.hex_e5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ErrorDataGeneratorsEqColumnPreDatumStatement
import Definitions.hex_18.hex_72.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStdFStdLvC
import Definitions.hex_47.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.Svd.Part.kerTie : ∀ (B : GlobalTheory.Mem.Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (O : Obj (w.D Z)), Part w Z (ofObj O) → O.ex.tw = w.tw Z ∧ O.ex.errX.piG = w.px.piG ∧ O.ex.errX.piT = w.px.piT ∧ TC.QpIs w.I O.X.Qp ∧ ∃ t : KerEntTied O.ex, TC.StdKer w.I w.l Z t ∧ t.Adapted ∧ t.TopPinned := by sorry
