-- Prove2me | Theorems.hex_ef.hex_29.Thm_GlobalTheory_Ex_AbPartIso_exists_equiv
-- name    : GlobalTheory.Ex.AbPartIso.exists_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:17:30.522578+00:00
-- url     : https://prove2.me/theorems/ef293e64-2593-598f-be7b-fc7544df2bfc
-- title:
--   Ab Part Iso: exists equiv
-- statement:
--   The Ab Part Iso construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AbelianPartsIsoLabelsOfThetaPointAndValues.lean#L29-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AbelianPartsIsoLabelsOfThetaPointAndValues.lean#L29-L49

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_f6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoOnG
import Definitions.hex_e8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartIsoCarriesCubeValuesStatement
import Definitions.hex_b2.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartIsoCarriesSymmetryValuesStatement
import Definitions.hex_24.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAbelianPartIsoThetaSectionScaleStatement
import Definitions.hex_17.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAbelianFibreIsoOfMatchedTorsionThetaStatement
import Definitions.hex_c7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProductIsoOfFibreIsoFieldStatement
import Definitions.hex_26.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionMapOfThetaMatchingStatement
import Definitions.hex_f5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartsIsoLabelsOfThetaPointAndValues
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.AbPartIso
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N N' : NumD F} (ν : NumOf D F N) (ν' : NumOf D' F N') {φ : TF (R := R) F ⊗ D.P.A ≅ TF (R := R) F ⊗ D'.P.A}

theorem GlobalTheory.Ex.AbPartIso.exists_equiv (hφ : HomF φ) : ∃ f : N.A ≃* N'.A, ∀ x, Carries ν ν' φ x (f x) := by sorry
