-- Prove2me | Theorems.hex_f1.hex_ac.Thm_GlobalTheory_CompanionTheory_LFGTorus_inn_dg
-- name    : GlobalTheory.CompanionTheory.LFGTorus.inn_dg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:00.771859+00:00
-- url     : https://prove2.me/theorems/f1ac342d-de0a-5898-9a8d-bb678c970f4a
-- title:
--   LFGTorus: inn dg
-- statement:
--   The LFGTorus construction uses the inn dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalTorusIntegralIdentity.lean#L48-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalTorusIntegralIdentity.lean#L48-L76

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_98.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusIntegralIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFGTorus
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFGTorus.inn_dg (ψ : AddChar F Circle) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h : GL (Fin 2) F) (t₁ t₂ : Fˣ) :
    inn ψ Φ h (dg t₁ t₂ 1) = mp (GeneralLinearGroup.det h) (-1) *
      pft ψ Φ ((h * dg2 t₁ t₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
        (fun j => (t₂ : F) * (((h * dg2 t₁ t₂)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 j) := by sorry
