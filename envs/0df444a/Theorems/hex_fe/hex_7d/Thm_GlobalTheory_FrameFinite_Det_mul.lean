-- Prove2me | Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
-- name    : GlobalTheory.FrameFinite.Det.mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:34:36.834403+00:00
-- url     : https://prove2.me/theorems/fe7d0977-a401-5230-a572-57a191103d09
-- title:
--   Det: mul
-- statement:
--   The Det construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsFiniteOfAmpleDeterminantFramesPullback.lean#L111-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsFiniteOfAmpleDeterminantFramesPullback.lean#L111-L122

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocallyQuasiFiniteOfTrivialOnFibres
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullback
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameFinite
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections GlobalTheory.FrameBasis
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {a : ℤ} {T T' T₀ T₁ T₂ : Over S} {n : ℕ}
variable {e : Fin n → SecM A L a T₁} {e₀ : Fin n → SecM A L a T₀} {e' : Fin n → SecM A L a T₂}

theorem GlobalTheory.FrameFinite.Det.mul [IsAffine T.left] (he₀ : StableBas e₀) {χ : T ⟶ T₁} {ρ : T ⟶ T₀} {χ' : T ⟶ T₂} {d d' m}
    (h : Det e e₀ χ ρ d) (h' : Det e' e₀ χ' ρ d') (hm : Det e e' χ χ' m) : d = m * d' := by sorry
