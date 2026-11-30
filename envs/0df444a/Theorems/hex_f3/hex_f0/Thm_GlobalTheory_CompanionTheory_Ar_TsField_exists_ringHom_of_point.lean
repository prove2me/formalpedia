-- Prove2me | Theorems.hex_f3.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_TsField_exists_ringHom_of_point
-- name    : GlobalTheory.CompanionTheory.Ar.TsField.exists_ringHom_of_point
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:46:34.853749+00:00
-- url     : https://prove2.me/theorems/f3f0cb6c-0300-5be0-97ba-20613a414bde
-- title:
--   Ts Field: exists ring Hom of point
-- statement:
--   The Ts Field construction uses the exists ring Hom of point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusKernelPrimeQuotient.lean#L76-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusKernelPrimeQuotient.lean#L76-L89

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_aa.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompactCentralizerTranslate
import Definitions.hex_82.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSurjectiveZmodOfNeZero
import Definitions.hex_8d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotient
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsField
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X]
  {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.Ar.TsField.exists_ringHom_of_point {A : Type} [CommRing A] (g : k →+* A) {a : Sp A ⟶ S}
    (t : Over.mk a ⟶ splitTorus S X) :
    ∃ ρ : AddMonoidAlgebra k X →+* A, ρ.comp (algebraMap k (AddMonoidAlgebra k X)) = g ∧
      ∀ χ, ρ (AddMonoidAlgebra.single χ 1) = charVal t χ := by sorry
