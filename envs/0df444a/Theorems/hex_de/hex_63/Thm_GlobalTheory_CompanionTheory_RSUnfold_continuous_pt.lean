-- Prove2me | Theorems.hex_de.hex_63.Thm_GlobalTheory_CompanionTheory_RSUnfold_continuous_pt
-- name    : GlobalTheory.CompanionTheory.RSUnfold.continuous_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:38.616018+00:00
-- url     : https://prove2.me/theorems/de63a3ab-4bf8-568c-9c2e-74be9322a888
-- title:
--   RSUnfold: continuous pt
-- statement:
--   The RSUnfold construction uses the continuous pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L210-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L210-L217

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold

theorem GlobalTheory.CompanionTheory.RSUnfold.continuous_pt {Y : Type*} [TopologicalSpace Y] {x : Y → 𝔸[ℚ]} {a z : Y → Jd} {κ : Y → G2}
    (hx : Continuous x) (ha : Continuous a) (hz : Continuous z) (hκ : Continuous κ) :
    Continuous fun y => pt (x y) (a y) (z y) (κ y) := by sorry
