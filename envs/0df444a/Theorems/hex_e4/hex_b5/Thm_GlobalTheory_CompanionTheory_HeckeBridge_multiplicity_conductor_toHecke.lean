-- Prove2me | Theorems.hex_e4.hex_b5.Thm_GlobalTheory_CompanionTheory_HeckeBridge_multiplicity_conductor_toHecke
-- name    : GlobalTheory.CompanionTheory.HeckeBridge.multiplicity_conductor_toHecke
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:27.008485+00:00
-- url     : https://prove2.me/theorems/e4b50dc9-0938-5baa-8a30-5a3d7cdefb7c
-- title:
--   Hecke Bridge: multiplicity conductor to Hecke
-- statement:
--   The Hecke Bridge construction uses the multiplicity conductor to Hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HeckeCharacterConductorExponent.lean#L113-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HeckeCharacterConductorExponent.lean#L113-L130

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_32.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIdeleCircle
import Definitions.hex_1d.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeCharacterConductorExponent
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.CompanionTheory.HeckeBridge GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar)
open Formalism.L2.Host (unif atFin unif_spec)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeBridge
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.HeckeBridge.multiplicity_conductor_toHecke (E : Type) [Field E] [NumberField E] (χ : HChar E) (hu : IsUnitary χ)
    (v : HeightOneSpectrum (𝓞 E)) (m : ℕ) (h : ExpAt χ v m) :
    multiplicity v.asIdeal (toHecke χ hu).conductor = m := by sorry
