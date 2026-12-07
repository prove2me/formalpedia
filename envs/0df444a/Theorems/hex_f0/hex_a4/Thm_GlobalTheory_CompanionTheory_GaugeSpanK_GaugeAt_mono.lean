-- Prove2me | Theorems.hex_f0.hex_a4.Thm_GlobalTheory_CompanionTheory_GaugeSpanK_GaugeAt_mono
-- name    : GlobalTheory.CompanionTheory.GaugeSpanK.GaugeAt.mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:20.711026+00:00
-- url     : https://prove2.me/theorems/f0a49847-34da-527c-89b7-e9310b2d9b39
-- title:
--   Gauge At: mono
-- statement:
--   The Gauge At construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaugeSmul.lean#L143-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaugeSmul.lean#L143-L172

import Mathlib
import Definitions.hex_85.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteGlobalStability_GenStable
import Definitions.hex_66.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaugeSmul
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_32.hex_4a.Thm_GroundTheory_LocalField_IsElementaryAt_mono
import Theorems.hex_a5.hex_1d.Thm_GroundTheory_LocalField_IsElementary_mono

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
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpanK
open Ad3 Ad3.K Ad3.K.GPK
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.GaugeSpanK.GaugeAt.mono {W : G3K K → ℂ} {Ω Ω' : Set (FiniteAdeleRing (𝓞 K) K)} {T T' : ℕ}
    (h : GaugeAt W Ω T) (hΩ : IsCompact Ω) (hs : Ω ⊆ Ω') (hT : T ≤ T') : GaugeAt W Ω' T' := by sorry
