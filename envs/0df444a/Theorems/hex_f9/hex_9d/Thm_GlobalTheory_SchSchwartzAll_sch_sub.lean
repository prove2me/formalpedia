-- Prove2me | Theorems.hex_f9.hex_9d.Thm_GlobalTheory_SchSchwartzAll_sch_sub
-- name    : GlobalTheory.SchSchwartzAll.sch_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:12:21.213952+00:00
-- url     : https://prove2.me/theorems/f99d4040-0504-5c41-8929-0ff38f4a6027
-- title:
--   Sch Schwartz All: sch sub
-- statement:
--   The Sch Schwartz All construction uses the sch sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchrodingerThetaEqSchwartzBruhat.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchrodingerThetaEqSchwartzBruhat.lean#L22-L31

import Mathlib
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_07.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatDoubledPairSchrodingerFunctionStatement
import Definitions.hex_71.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatIffMemAdelicMatrixSchwartzSpaceStatement
import Definitions.hex_c3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsThetaFunctionSchrodingerFunctionEqStatement
import Definitions.hex_e4.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledPairThetaFunctionEqZeroOfSchrodingerEqZerStatement
import Definitions.hex_c3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerThetaEqSchwartzBruhat
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
open GlobalTheory GlobalTheory.SchSchwartzAll

theorem GlobalTheory.SchSchwartzAll.sch_sub {D : D7} {ψ : AddChar (AF D.host.F) ℂ} (hψ : Continuous ψ) {A B : HSp D} {ν : Measure (WO A B)}
    {𝓨 : Set (WO A B)} (hν : IsCovolOne (ratL B A) ν 𝓨) {f f' : WO (dblSp A) B → ℂ}
    (hf : IsThetaFunO ψ (dblSp A) B f) (hf' : IsThetaFunO ψ (dblSp A) B f') :
    sch ψ A B ν 𝓨 (f - f') = sch ψ A B ν 𝓨 f - sch ψ A B ν 𝓨 f' := by sorry
