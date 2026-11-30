-- Prove2me | Theorems.hex_ed.hex_b0.Thm_GlobalTheory_CompanionTheory_PlaneSA_Additive_exists_norm_bound
-- name    : GlobalTheory.CompanionTheory.PlaneSA.Additive.exists_norm_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:06:36.254298+00:00
-- url     : https://prove2.me/theorems/edb0f775-1667-5b01-b97b-22b5d3d0ff3c
-- title:
--   Additive: exists norm bound
-- statement:
--   The Additive construction uses the exists norm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeakApproximationIntegral.lean#L134-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeakApproximationIntegral.lean#L134-L145

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_76.hex_fb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSupported
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology NumberField.mixedEmbedding
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Additive
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.PlaneSA.Additive.exists_norm_bound {C : Set (InfiniteAdeleRing F)} (hC : IsCompact C) :
    ∃ R : ℝ, 0 < R ∧ ∀ c ∈ C, ∀ w : InfinitePlace F, ‖c w‖ ≤ R := by sorry
