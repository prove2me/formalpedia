-- Prove2me | Theorems.hex_dd.hex_0f.Thm_PositivityTheory_Rg_BcB_F_F5_Bo_GlobalFixedVectorsAlt_tendsto_of_eq_on
-- name    : PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt.tendsto_of_eq_on
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:39:52.401186+00:00
-- url     : https://prove2.me/theorems/dd0f11bc-a26d-5126-9d3b-e3e8f0bbc1a6
-- title:
--   Global Fixed Vectors Alt: tendsto of eq on
-- statement:
--   The Global Fixed Vectors Alt construction uses the tendsto of eq on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/FiniteDiscreteFamilies/LocalCompatibilityGL/GlobFix.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/FiniteDiscreteFamilies/LocalCompatibilityGL/GlobFix.lean#L29-L42

import Definitions.hex_32.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinDiscNOf
import Definitions.hex_50.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_EventuallySatV
import Definitions.hex_31.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocEqOneOfMemGam
import Definitions.hex_16.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsIrreducibleIff
import Definitions.hex_09.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_GlobFix
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CuspRep.LocEx
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.F5.Bo
open PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
omit [IsCMField E]

theorem PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt.tendsto_of_eq_on (c : Af E) (hc : ∀ u, pLoc E u c ∈ u.adicCompletionIntegers E)
    (x : Finset (HeightOneSpectrum (𝓞 E)) → Af E) (hx : ∀ F u, pLoc E u (x F) ∈ u.adicCompletionIntegers E)
    (hxc : ∀ F, ∀ u ∈ F, pLoc E u (x F) = pLoc E u c) : Tendsto x atTop (𝓝 c) := by sorry
