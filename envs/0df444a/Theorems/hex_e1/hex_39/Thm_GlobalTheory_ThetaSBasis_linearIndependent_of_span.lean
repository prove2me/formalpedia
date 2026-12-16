-- Prove2me | Theorems.hex_e1.hex_39.Thm_GlobalTheory_ThetaSBasis_linearIndependent_of_span
-- name    : GlobalTheory.ThetaSBasis.linearIndependent_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:26:01.217869+00:00
-- url     : https://prove2.me/theorems/e139dd26-21cd-5f0b-a192-9808ffc6a7b4
-- title:
--   Theta SBasis: linear Independent of span
-- statement:
--   The Theta SBasis construction uses the linear Independent of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealisedThetaSystemOfUniversalSectionBasis.lean#L76-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealisedThetaSystemOfUniversalSectionBasis.lean#L76-L132

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemRealisationRegularAtPrime
import Definitions.hex_2e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaSectionGeneratorPower
import Definitions.hex_49.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGoodTorsionTranslateGeometricPoint
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCover
import Definitions.hex_7c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealisedThetaSystemOfUniversalSectionBasis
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ThetaReal
noncomputable section
open GlobalTheory GlobalTheory.ThetaSBasis
open VVRank

theorem GlobalTheory.ThetaSBasis.linearIndependent_of_span (hS : SecBaseChangeAnySt) {R : Type} [CommRing R] [IsDomain R]
    (P : PolAV (Sp R)) (N : ℕ) (hN : 1 ≤ N) {κ : Type} [Fintype κ]
    (t : κ → SecM P.A P.L N (baseOver (Sp R))) (hcard : Fintype.card κ = N ^ P.g)
    (hspan : ⊤ ≤ Submodule.span Γ((baseOver (Sp R)).left, ⊤) (Set.range t)) :
    LinearIndependent Γ((baseOver (Sp R)).left, ⊤) t := by sorry
