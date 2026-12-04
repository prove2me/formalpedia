-- Prove2me | Theorems.hex_f8.hex_07.Thm_GlobalTheory_AlgGroupAdic_exists_grpObj_of_thickenings
-- name    : GlobalTheory.AlgGroupAdic.exists_grpObj_of_thickenings
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:03:45.440503+00:00
-- url     : https://prove2.me/theorems/f807db2d-df9f-590e-9f5c-fecfbf3f43ea
-- title:
--   Alg Group Adic: exists grp Obj of thickenings
-- statement:
--   The Alg Group Adic construction uses the exists grp Obj of thickenings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupAlgebraisation.lean#L130-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupAlgebraisation.lean#L130-L151

import Mathlib
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_9c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAbelianSchemeOfAbelianThickenings
import Definitions.hex_da.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupAlgebraisation
import Theorems.hex_ce.hex_92.Thm_GlobalTheory_AlgGroup_exists_point
import Theorems.hex_61.hex_d0.Thm_GlobalTheory_AlgGroup_word_compat
import Theorems.hex_de.hex_f6.Thm_GlobalTheory_AlgGroup_word_points

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AlgGroupAdic
open GlobalTheory.AlgGroup (exists_point word_compat word_points)
variable {R : Type} [CommRing R] {I : Ideal R}
  {Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} {B : Over (Spec (CommRingCat.of R))}
  {b : ∀ e, (Y e).left ⟶ B.left}

theorem GlobalTheory.AlgGroupAdic.exists_grpObj_of_thickenings : GlobalTheory.Published.FormalAlgebraisation.Morphisms → ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R), IsAdicComplete I R → ∀ (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) [∀ e, GrpObj (Y e)] (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left), (∀ e, IsCommMonObj (Y e)) → (∀ e, IsGrpPullback (Y e) (Y (e + 1)) (thickTrans R I e) (β e)) → ∀ (B : Over (Spec (CommRingCat.of R))) (b : ∀ e, (Y e).left ⟶ B.left), IsProper B.hom → (∀ e, IsPullback (b e) (Y e).hom B.hom (thick R I e)) → (∀ e, β e ≫ b (e + 1) = b e) → ∃ _ : GrpObj B, IsCommMonObj B ∧ ∀ e, IsGrpPullback (Y e) B (thick R I e) (b e) := by sorry
