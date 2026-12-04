-- Prove2me | Theorems.hex_df.hex_d7.Thm_GlobalTheory_DownLift_GenFinite_LiftOp_typeVec_move
-- name    : GlobalTheory.DownLift.GenFinite.LiftOp.typeVec_move
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:32:30.091207+00:00
-- url     : https://prove2.me/theorems/dfd71214-90e7-553a-b1e7-e65f3642bb6d
-- title:
--   Lift Op: type Vec move
-- statement:
--   The Lift Op construction uses the type Vec move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLevelTypeMemSpanAverages.lean#L80-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLevelTypeMemSpanAverages.lean#L80-L96

import Mathlib
import Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisOAdd
import Definitions.hex_ef.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanKilledUnionAveragesStatement
import Definitions.hex_d1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MirabolicDetCharacterFunctionConjStatement
import Definitions.hex_0e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLevelTypeMemSpanAverages
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenFinite GlobalTheory.DownLift.GenFinite.LiftOp
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.DownLift.GenFinite.LiftOp.typeVec_move (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (hP : R.FullP) {κ : GA D (Vc D i)}
    (hκG : κ ∈ GfC (Vc D i))
    (hκ : finE (Vc D i) κ ∈ Formalism.L2.DIV.parLev D.sp.cm (Vc D i).gram (R.βV i) (R.datVt i t))
    {φ : WO (Vc D i) (Wc D i) → ℂ} (hφ : TypeVec R i t φ) : TypeVec R i t (R.ωP i t (κ⁻¹, 1) φ) := by sorry
