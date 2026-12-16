-- Prove2me | Theorems.hex_ea.hex_60.Thm_GlobalTheory_FinAtP_charpoly_formGroupToPadicPoints_component
-- name    : GlobalTheory.FinAtP.charpoly_formGroupToPadicPoints_component
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:54:26.016231+00:00
-- url     : https://prove2.me/theorems/ea60abbc-740a-5ab3-891e-75de4311cccc
-- title:
--   Fin At P: charpoly form Group To Padic Points component
-- statement:
--   The Fin At P construction uses the charpoly form Group To Padic Points component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyFormGroupToPadicPointsComponent.lean#L234-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyFormGroupToPadicPointsComponent.lean#L234-L238

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulNormLeOne
import Definitions.hex_82.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceKq
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_5a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisIntKQ
import Definitions.hex_7f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyFormGroupToPadicPointsComponent
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.FinAtP
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FinAtP.charpoly_formGroupToPadicPoints_component (G : HTGroup p) (β : G.Cˣ) (y : grp G β) (w : Fin G.m) :
    (((toP1 G β y).2 w : GL (Fin G.n) (KQ p (G.Fw w) 1)) : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) 1)).charpoly =
      (G.rho w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)).charpoly.map (inclK p (G.Fw w) 1).toRingHom := by sorry
