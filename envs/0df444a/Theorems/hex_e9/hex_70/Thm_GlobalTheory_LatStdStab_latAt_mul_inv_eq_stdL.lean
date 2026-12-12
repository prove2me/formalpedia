-- Prove2me | Theorems.hex_e9.hex_70.Thm_GlobalTheory_LatStdStab_latAt_mul_inv_eq_stdL
-- name    : GlobalTheory.LatStdStab.latAt_mul_inv_eq_stdL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:37:42.5203+00:00
-- url     : https://prove2.me/theorems/e970209e-0635-549e-8d93-b801f7fc985c
-- title:
--   Lat Std Stab: lat At mul inv eq std L
-- statement:
--   The Lat Std Stab construction uses the lat At mul inv eq std L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeOfStabiliserMulInvEqStandardLattice.lean#L26-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeOfStabiliserMulInvEqStandardLattice.lean#L26-L51

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeOrbitVectorsMovedPair
import Definitions.hex_84.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnLatticeComapEqStandardLattice
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Definitions.hex_7e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeOfStabiliserMulInvEqStandardLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
noncomputable section
open GlobalTheory GlobalTheory.LatStdStab
open Matrix
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.LatStdStab.latAt_mul_inv_eq_stdL : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GlobalTheory.ChiGrid.GridData L sc} {W : G.Weil}
    (S : GridChoice W Set.univ) (X : Node), DefNode D.R.m X → ∀ k : FinPt G X,
    (∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat (S.N.fr X)) ↔
        Matrix.mulVec (Formalism.IndefR.Lev.finE (G.V X) k.1).1 v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat (S.N.fr X))) →
    GlobalTheory.SumSize.latAt S X (k * (S.N.u X)⁻¹) = stdL D _ := by sorry
