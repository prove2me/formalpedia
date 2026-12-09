-- Prove2me | Theorems.hex_f6.hex_96.Thm_GlobalTheory_Mem_R3_LiftBrg_SplitLoc_mem_levJ_iff
-- name    : GlobalTheory.Mem.R3.LiftBrg.SplitLoc.mem_levJ_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:48:43.106984+00:00
-- url     : https://prove2.me/theorems/f6967de7-d4f3-5424-9380-6bbda236615d
-- title:
--   Split Loc: mem lev J iff
-- statement:
--   The Split Loc construction uses the mem lev J iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceSupportLevelStandardCoordinates.lean#L116-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceSupportLevelStandardCoordinates.lean#L116-L146

import Mathlib
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_9a.hex_6f.Def_Formalism_LocalToGlobal_Columns_MtHeckeSum
import Definitions.hex_24.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitHeckeElementLabelZerosThenNegOnes
import Definitions.hex_19.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharEqOneInertPrimeOffLevel
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_f1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceSupportLevelStandardCoordinates
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
open GlobalTheory.Mem.R3.LiftBrg
set_option maxHeartbeats 2000000
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.SplitLoc

theorem GlobalTheory.Mem.R3.LiftBrg.SplitLoc.mem_levJ_iff {D : D7} (V : HSp D) (β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank)
    (x : Bridge.Gf V) (v : HeightOneSpectrum (𝓞 D.host.F)) (hloc : GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.LocAt V v x)
    (hU : Formalism.UG.bc (swapAE D) (x : GL (Fin V.rank) _) ∈ UA D.sp.cm V.gram)
    (hoff : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP.under (𝓞 D.host.F) ≠ v) :
    x ∈ (levEnv V β L).J ↔ Formalism.UG.bc (swapAE D) (x : GL (Fin V.rank) _) ∈ Formalism.L2.DIV.St β := by sorry
