-- Prove2me | Theorems.hex_de.hex_90.Thm_P2M_Formalism_IndefR_Fin_PDB_mt_mul__ab284397ba82
-- name    : P2M_Formalism_IndefR_Fin_PDB_mt_mul__ab284397ba82
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:56:04.833868+00:00
-- url     : https://prove2.me/theorems/de907fa2-53fd-5568-a454-30b9e3075a13
-- title:
--   P2 M Formalism Indef R Fin PDB mt mul  ab284397ba82: P2 M Formalism Indef R Fin PDB mt mul  ab284397ba82
-- statement:
--   The P2 M Formalism Indef R Fin PDB mt mul  ab284397ba82 construction uses the P2 M Formalism Indef R Fin PDB mt mul  ab284397ba82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsNatIntFMat.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsNatIntFMat.lean#L19-L20

import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5c.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsNatIntFMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_Fin_PDB_mt_mul__ab284397ba82 (V : HSp D) (a b : GA D V) : mt V (a * b) = mt V a * mt V b := by sorry

alias «Formalism».«IndefR».«Fin».«PDB».«mt_mul'» := P2M_Formalism_IndefR_Fin_PDB_mt_mul__ab284397ba82
