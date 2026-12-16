-- Prove2me | Theorems.hex_f7.hex_66.Thm_GlobalTheory_RowClaim_RealTypeOf_colFn_realType
-- name    : GlobalTheory.RowClaim.RealTypeOf.colFn_realType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:03:54.938857+00:00
-- url     : https://prove2.me/theorems/f766532d-8a30-5997-87c5-a3b02827f371
-- title:
--   Real Type Of: col Fn real Type
-- statement:
--   The Real Type Of construction uses the col Fn real Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealModelSq.lean#L170-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealModelSq.lean#L170-L173

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_f4.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDataStabilizer
import Definitions.hex_85.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemLevelOfThetaDatumNeZero
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealModelSq
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowClaim GlobalTheory.RowClaim.RealTypeOf
open GlobalTheory.CoefModel
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}

theorem GlobalTheory.RowClaim.RealTypeOf.colFn_realType (ch : Choice R) : ∃ Λ : Module.Dual ℂ (VV ℂ (wt ch.G (.top 0))), ∀ a g,
    colFn ch a g = Λ (rhoK (wt ch.G (.top 0)) (invTrK (realGL ch.W.θ (ch.G.V (.top 0)) g⁻¹))
      (psiC (ch.Psi a) (GlobalTheory.IndefiniteRowSideFullHecke.BasisPolynomialParabolics.fp (ch.G.V (.top 0)) g))) := by sorry
