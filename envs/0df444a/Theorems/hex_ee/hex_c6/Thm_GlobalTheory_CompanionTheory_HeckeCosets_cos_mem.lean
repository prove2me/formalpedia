-- Prove2me | Theorems.hex_ee.hex_c6.Thm_GlobalTheory_CompanionTheory_HeckeCosets_cos_mem
-- name    : GlobalTheory.CompanionTheory.HeckeCosets.cos_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:07.876557+00:00
-- url     : https://prove2.me/theorems/eec6cf65-8588-5e3c-91ed-d785bbc6cf3f
-- title:
--   Hecke Cosets: cos mem
-- statement:
--   The Hecke Cosets construction uses the cos mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L195-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L195-L208

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.HeckeCosets.cos_mem {ϖ : Fˣ} {B : Finset F} (hR : Reps ϖ B) (i : Option B) :
    ∀ a b, (cos ϖ (i.map Subtype.val)) a b ∈ 𝒪[F] := by sorry
