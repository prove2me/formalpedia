-- Prove2me | Theorems.hex_f9.hex_87.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_isKsForm_of_iso
-- name    : GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.isKsForm_of_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:38:21.685756+00:00
-- url     : https://prove2.me/theorems/f987a1b0-db37-5eab-a723-d60152e12539
-- title:
--   Lat Span: is Ks Form of iso
-- statement:
--   The Lat Span construction uses the is Ks Form of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeFamilyAdoptionSecond.lean#L406-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeFamilyAdoptionSecond.lean#L406-L443

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Definitions.hex_d3.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NMjT
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SemilinearExtensionBases
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisTensor
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_6a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsFurther
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroupAverageFixedPoints
noncomputable section
open scoped TensorProduct
open Module NumberField
open GroupAverageFixedPoints.GlobalTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
open GlobalTheory.IndefiniteRowSideFullHecke.SemilinearExtensionBases
open Formalism.IndefR.NX Formalism.IndefR.Arith
variable {LL Ks Ks' WL WL' G G' : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
  [Field Ks'] [NumberField Ks'] [Algebra Ks' LL]
  [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL] [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL]
  [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
  [AddCommGroup WL'] [Module LL WL'] [Module Ks' WL'] [IsScalarTower Ks' LL WL'] [Module (𝓞 LL) WL']
  [IsScalarTower (𝓞 LL) LL WL'] [Module (𝓞 Ks') WL'] [IsScalarTower (𝓞 Ks') Ks' WL']
  {W W' : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
  [∀ σ, NormedAddCommGroup (W' σ)] [∀ σ, InnerProductSpace ℂ (W' σ)] [Group G] [Group G']

theorem GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.isKsForm_of_iso {A : FormsL LL Ks WL W G} {A' : FormsL LL Ks' WL' W' G'} (I : FormsIso A A')
    (h : A'.IsKsForm) : A.IsKsForm := by sorry
