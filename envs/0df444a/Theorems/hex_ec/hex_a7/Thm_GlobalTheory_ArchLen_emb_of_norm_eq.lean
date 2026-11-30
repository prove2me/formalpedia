-- Prove2me | Theorems.hex_ec.hex_a7.Thm_GlobalTheory_ArchLen_emb_of_norm_eq
-- name    : GlobalTheory.ArchLen.emb_of_norm_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:24:20.278154+00:00
-- url     : https://prove2.me/theorems/eca7ccfe-0a23-5bba-adfa-c99f9e3eecc3
-- title:
--   Arch Len: emb of norm eq
-- statement:
--   The Arch Len construction uses the emb of norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormRsmulRight.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormRsmulRight.lean#L77-L84

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChangeStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_08.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormRsmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open scoped Classical
open GlobalTheory GlobalTheory.ArchLen
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ArchLen.emb_of_norm_eq {ρ ρ' : E →+* ℂ} (h : ∀ a : 𝓞 E, ‖ρ (a : E)‖ = ‖ρ' (a : E)‖) :
    ρ = ρ' ∨ ComplexEmbedding.conjugate ρ = ρ' := by sorry
