-- Prove2me | Theorems.hex_fc.hex_79.Thm_GlobalTheory_Core_Rk_WeylValue_integral_periodise
-- name    : GlobalTheory.Core.Rk.WeylValue.integral_periodise
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:37:13.68106+00:00
-- url     : https://prove2.me/theorems/fc7924e2-7d1b-579c-965c-78aed038832b
-- title:
--   Weyl Value: integral periodise
-- statement:
--   The Weyl Value construction uses the integral periodise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelSectionWeylElementEqSchrodingerIntegral.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelSectionWeylElementEqSchrodingerIntegral.lean#L21-L44

import Mathlib
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_46.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledThetaEqSumSchrodingerFunctionPeriodisatioStatement
import Definitions.hex_e9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledPairSchrodingerFunctionContinuousIntegrabStatement
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalSourceActsOnOrientedThetaBySubstitution
import Definitions.hex_29.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionInvariantRationalLeviGL
import Definitions.hex_17.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelSectionWeylElementEqSchrodingerIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.WeylValue
variable {D : D7}

theorem GlobalTheory.Core.Rk.WeylValue.integral_periodise {m n : ℕ} {ν : Measure (Mx D m n)} {𝓨 : Set (Mx D m n)}
    (hν : IsCovolOne (ratMx D m n) ν 𝓨) (φ F : Mx D m n → ℂ) (hφ : Integrable φ ν)
    (hF : ∀ x, HasSum (fun ξ : Matrix (Fin m) (Fin n) D.host.E => φ (x + rat ξ)) (F x)) :
    ∫ x in 𝓨, F x ∂ν = ∫ x, φ x ∂ν := by sorry
