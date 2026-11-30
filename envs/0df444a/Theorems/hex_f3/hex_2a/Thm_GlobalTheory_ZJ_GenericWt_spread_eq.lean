-- Prove2me | Theorems.hex_f3.hex_2a.Thm_GlobalTheory_ZJ_GenericWt_spread_eq
-- name    : GlobalTheory.ZJ.GenericWt.spread_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:33:35.409218+00:00
-- url     : https://prove2.me/theorems/f32a3c1d-006c-5018-99e3-7a1759adb270
-- title:
--   Generic Wt: spread eq
-- statement:
--   The Generic Wt construction uses the spread eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusStableWeightsGenericFibre.lean#L95-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusStableWeightsGenericFibre.lean#L95-L115

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ GlobalTheory.ZJ.SplitPull
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericWt
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] (X : Over (Sp R))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] {Sg : Set (Sp R)} (hD : Dense Sg)
include hD

theorem GlobalTheory.ZJ.GenericWt.spread_eq (u v : Γ(X.left, ⊤))
    (H : ∀ x ∈ Sg, ∃ (K : Type) (_ : Field K) (t : Sp K ⟶ Sp R), Set.range t = {x} ∧
      ∀ (T : Over (Sp K)) (φ : Over.mk (T.hom ≫ t) ⟶ X), φ.left.appTop.hom u = φ.left.appTop.hom v)
    (T : Over (Sp (FractionRing R))) (φ : Over.mk (T.hom ≫ Out.jK R) ⟶ X) :
    φ.left.appTop.hom u = φ.left.appTop.hom v := by sorry
