-- Prove2me | Theorems.hex_f4.hex_08.Thm_GlobalTheory_DepthBoundTest_theta_mem_lattice
-- name    : GlobalTheory.DepthBoundTest.theta_mem_lattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:46:54.3905+00:00
-- url     : https://prove2.me/theorems/f4085a0a-1965-52df-8025-e97c1810313f
-- title:
--   Depth Bound Test: theta mem lattice
-- statement:
--   The Depth Bound Test construction uses the theta mem lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ThetaMemLattice.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ThetaMemLattice.lean#L79-L85

import Mathlib
import Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_4e.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_FormAtOfClause
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NuAlgLeOfCharts
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ThetaMemLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthBoundTest
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
variable {D : D7}
variable {L : SizeData₂ D} {P : ParameterChoice' D L}

theorem GlobalTheory.DepthBoundTest.theta_mem_lattice (Tp : ParamsT D L P) (hK : DV.KapDef D) {T : Top D} (h : LawsP T) {j : ℕ} (hj : InR D j)
    {f : T.R j} (hf : f ∈ T.th j (lR Tp hK j)) :
    ∃ F ∈ (recPJ h j hj).thAll (lR Tp hK j), F.1 = f := by sorry
