-- Prove2me | Theorems.hex_e8.hex_c3.Thm_GlobalTheory_LatCoordRed_crd_smul
-- name    : GlobalTheory.LatCoordRed.crd_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T04:05:45.385568+00:00
-- url     : https://prove2.me/theorems/e8c32da1-05a7-5387-a130-70b87ac4a030
-- title:
--   Lat Coord Red: crd smul
-- statement:
--   The Lat Coord Red construction uses the crd smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCoordinatesModPrimeSelfDualStabilizer.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCoordinatesModPrimeSelfDualStabilizer.lean#L56-L62

import Mathlib
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_c7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinatesModPrimeSelfDualStabilizer
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.LevDesc (TypeFrame IsTypeLevel typeRed)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters (Sq LevelGroup levelU psiU)
open GlobalTheory.LevPull (CongMod)
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LatCoordRed
open GlobalTheory.LevelActionPinned (sw SI)
variable {D : D7}

theorem GlobalTheory.LatCoordRed.crd_smul (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (c b : D.host.E)
    (z : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E) :
    crd V β c (((1 : Af D.host.F) ⊗ₜ[D.host.F] b) • z) = (b ⊗ₜ[D.host.F] (1 : Af D.host.F)) • crd V β c z := by sorry
