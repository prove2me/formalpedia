-- Prove2me | Theorems.hex_fc.hex_aa.Thm_GlobalTheory_UnifPowAdm_prK_snd
-- name    : GlobalTheory.UnifPowAdm.prK_snd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:51:51.391977+00:00
-- url     : https://prove2.me/theorems/fcaa1a41-14cf-52fb-8c5d-76d7d495481d
-- title:
--   Unif Pow Adm: pr K snd
-- statement:
--   The Unif Pow Adm construction uses the pr K snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExpandsFunctional.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExpandsFunctional.lean#L81-L83

import Mathlib
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_f4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BoxLeOfComp
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_2d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZero
import Definitions.hex_5f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyLinearEquivOfRel
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxFamLinearIndependent
import Definitions.hex_92.hex_77.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ImportsBis
import Definitions.hex_22.hex_14.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalBoxSecGPre
import Definitions.hex_d6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RankAndGOfIsPowDeg
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsBoxSecKOfPull
import Definitions.hex_15.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UniformisationPowerWithoutExpansionStatement
import Definitions.hex_8f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnifPowAdm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ}
  {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  {LG : LB G.left} {LG' : LB G'.left}

theorem GlobalTheory.UnifPowAdm.prK_snd (pG : IsPowGrp G' G j) (i : Fin j) :
    prK pG i ≫ pullback.snd G.hom (jK R) = pullback.snd G'.hom (jK R) := by sorry
