-- Prove2me | Theorems.hex_fa.hex_0b.Thm_P2M_GlobalTheory_DictionaryCast_castDict_sum_smul__e625f5ef4d08
-- name    : P2M_GlobalTheory_DictionaryCast_castDict_sum_smul__e625f5ef4d08
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:14:26.137759+00:00
-- url     : https://prove2.me/theorems/fa0b63ac-d87d-5f45-89fb-f52ef8b2f9a5
-- title:
--   P2 M Global Theory Dictionary Cast cast Dict sum smul  e625f5ef4d08: P2 M Global Theory Dictionary Cast cast Dict sum smul  e625f5ef4d08
-- statement:
--   The P2 M Global Theory Dictionary Cast cast Dict sum smul  e625f5ef4d08 construction uses the P2 M Global Theory Dictionary Cast cast Dict sum smul  e625f5ef4d08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupLatticeCombOfBaseInt.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupLatticeCombOfBaseInt.lean#L34-L37

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_6a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCuspFormsAllEmbeddingsOfInclusionReading
import Definitions.hex_76.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupLatticeLocalisationOfUnitBall
import Definitions.hex_59.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KapTopLastPosRun
import Definitions.hex_0f.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteReal_FWCentral
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_b2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyAlgHomOfIsIntegral
import Definitions.hex_b4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunctionStatement
import Definitions.hex_63.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupLatticeCombOfBaseInt
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.DictionaryCast
open Formalism.IndefR.FWT Formalism.L2.Pj
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T0 : Type}
  {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {Rl : RealDat3 D A3 Ks} {cG : G0 Rl.Pg D.R.r ≃* G0g D.nd} {S : NX.RatDat D.ntw}

theorem P2M_GlobalTheory_DictionaryCast_castDict_sum_smul__e625f5ef4d08 {V W : HSp D} (e : V = W) {m : ℕ} (a : Fin m → ℂ) (ψ : Fin m → GA D V → ℂ) (g : GA D W) :
    castDict e (∑ i, a i • ψ i) g = ∑ i, a i * castDict e (ψ i) g := by sorry

alias «GlobalTheory».«DictionaryCast».«castDict_sum_smul'» := P2M_GlobalTheory_DictionaryCast_castDict_sum_smul__e625f5ef4d08
