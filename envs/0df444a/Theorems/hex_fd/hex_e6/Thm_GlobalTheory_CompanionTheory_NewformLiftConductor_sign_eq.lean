-- Prove2me | Theorems.hex_fd.hex_e6.Thm_GlobalTheory_CompanionTheory_NewformLiftConductor_sign_eq
-- name    : GlobalTheory.CompanionTheory.NewformLiftConductor.sign_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:32.538527+00:00
-- url     : https://prove2.me/theorems/fde60246-7d7d-5d62-a87f-bbbc11c1166c
-- title:
--   Newform Lift Conductor: sign eq
-- statement:
--   The Newform Lift Conductor construction uses the sign eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L367-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L367-L399

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductor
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftConductor
open Ad3 Ad3.R
open IdeleGroup (finiteUnitsSingle finiteComponent ofFinite prodEquiv diagonal)
variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {ω : HeckeCharacter ℚ}

theorem GlobalTheory.CompanionTheory.NewformLiftConductor.sign_eq (h : Om N χ ω) (k : ℕ) (hk : χ (-1) = (-1) ^ k) (S : Finset Pl)
    (hS : ∀ v, pOf v ∣ N → v ∈ S) : ∏ v ∈ S, ((localChar ω v (-1) : ℂˣ) : ℂ) = (-1) ^ k := by sorry
