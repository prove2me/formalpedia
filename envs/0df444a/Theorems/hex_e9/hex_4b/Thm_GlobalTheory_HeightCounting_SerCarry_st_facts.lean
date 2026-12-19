-- Prove2me | Theorems.hex_e9.hex_4b.Thm_GlobalTheory_HeightCounting_SerCarry_st_facts
-- name    : GlobalTheory.HeightCounting.SerCarry.st_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T07:42:00.957204+00:00
-- url     : https://prove2.me/theorems/e94b457f-7a67-5f91-a39c-c96e0833c6de
-- title:
--   Ser Carry: st facts
-- statement:
--   The Ser Carry construction uses the st facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/Lb1OfRestagingBound.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/Lb1OfRestagingBound.lean#L28-L31

import Mathlib
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaPsi
import Definitions.hex_41.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExportTieMove
import Definitions.hex_e5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMove
import Definitions.hex_37.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Lb1OfRestagingBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2c.hex_a3.Thm_Formalism_L2_Col_Val_rat
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_cf.hex_ee.Thm_GlobalTheory_SeriesTie_ExportTie_rat
import Theorems.hex_8e.hex_20.Thm_GlobalTheory_TwInputs_Move_RealMove_Sb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerCarry
open GlobalTheory.HeightCounting.SerMove GlobalTheory.Mem.R3.Tr

theorem GlobalTheory.HeightCounting.SerCarry.st_facts {hL : GlobalTheory.Published.LocalLanglandsGL} {K : Ctx} {B : Base} {f : Top.Fr B.toPre} {T : TwDat B} {w : ColW B f T}
    {P : Pre2 K w} {x : St P} (l : LI hL x) (g : Geo x) (hg : GlobalTheory.RealGeo.InGeo g) (a : BigHost (Dof x)) :
    HkAd (sideAt x g hg a) l.rat.In.Sb ((l.rat.In.hL)) ∧ KeepsMat (D := Dof x) fun i => (l.mt.ad.PV i).ψ := by sorry
