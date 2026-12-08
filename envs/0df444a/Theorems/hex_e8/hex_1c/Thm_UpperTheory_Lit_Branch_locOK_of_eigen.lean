-- Prove2me | Theorems.hex_e8.hex_1c.Thm_UpperTheory_Lit_Branch_locOK_of_eigen
-- name    : UpperTheory.Lit.Branch.locOK_of_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:51:46.473947+00:00
-- url     : https://prove2.me/theorems/e81c1b11-2c49-502b-80fb-1ceacc08aad3
-- title:
--   Branch: loc OK of eigen
-- statement:
--   The Branch construction uses the loc OK of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/BranchPack.lean#L107-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/BranchPack.lean#L107-L203

import Definitions.hex_1a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanSignatureFrames
import Mathlib
import Definitions.hex_d9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealVectorsAllPlacesOfLocalDataStatement
import Definitions.hex_7a.hex_9c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchDefs
import Definitions.hex_82.hex_de.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchPack
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Branch
open GlobalTheory.PackLoc

theorem UpperTheory.Lit.Branch.locOK_of_eigen : RealInputE → ∃ C : ℝ, 0 ≤ C ∧ Ev fun {D} _ _ {sc} {G} W _ => ∀ (M₀ : DSModel (Yc D 0) (parB (Ptw D) 0))
  (MP : DSModel (G.V (.core 0)) (Node.par D sc.cGap (.core 0))) (τ : D.what₂.Tau),
  ∃ (εA : Fin (Yc D 0).rank → Bool) (A : Matrix (Fin (Yc D 0).rank) (Fin (Yc D 0).rank) ℂ) (εB : Fin (G.V (.core 0)).rank → Bool)
    (B : Matrix (Fin (G.V (.core 0)).rank) (Fin (G.V (.core 0)).rank) ℂ) (v₀ : MP.H τ)
    (g₀ : Matrix (Fin (G.V (.core 0)).rank) (Fin (G.V (.core 0)).rank) ℂ) (w : M₀.H τ) (c : ℂ),
    GlobalTheory.PackLoc.LocOK W.θ G.sp.dec0 M₀ MP τ (6 * C * ((D.R.r : ℝ) + 1) ^ 4 * Real.log sc.b) εA A εB B v₀ g₀ w c := by sorry
