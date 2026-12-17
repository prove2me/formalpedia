-- Prove2me | Theorems.hex_fe.hex_c8.Thm_GlobalTheory_ShFam_Pad_mdlOf_omW_Dv
-- name    : GlobalTheory.ShFam.Pad.mdlOf_omW_Dv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:59:20.110191+00:00
-- url     : https://prove2.me/theorems/fec829ea-a497-57d3-a2c8-adc5d6fb0851
-- title:
--   Pad: mdl Of om W Dv
-- statement:
--   The Pad construction uses the mdl Of om W Dv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AdmissibleRepresentationFactorisation.lean#L191-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AdmissibleRepresentationFactorisation.lean#L191-L191

import Mathlib
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemNonunitsOfInduces
import Definitions.hex_28.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentFamilyOfUniqueLiftPrime
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} [Fact p.Prime] {hp : p.Prime}
  {W : ValuationSubring ℂ} {hW : (p : ℂ) ∈ W.nonunits} (z : AdmAt S κ hp hW) (jc : DV.KW p →+* ℂ)

theorem GlobalTheory.ShFam.Pad.mdlOf_omW_Dv (k) : (mdlOf z jc).omW.Dv k = -(mdlOf z jc).lieW.Dv k.rev := by sorry
