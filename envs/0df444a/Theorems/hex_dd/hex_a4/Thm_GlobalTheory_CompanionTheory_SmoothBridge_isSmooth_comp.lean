-- Prove2me | Theorems.hex_dd.hex_a4.Thm_GlobalTheory_CompanionTheory_SmoothBridge_isSmooth_comp
-- name    : GlobalTheory.CompanionTheory.SmoothBridge.isSmooth_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:11.376143+00:00
-- url     : https://prove2.me/theorems/dda40e07-c5a6-51df-9b58-07dcb68e4186
-- title:
--   Smooth Bridge: is Smooth comp
-- statement:
--   The Smooth Bridge construction uses the is Smooth comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothCompContinuous.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothCompContinuous.lean#L12-L15

import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_89.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothCompContinuous
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothBridge

theorem GlobalTheory.CompanionTheory.SmoothBridge.isSmooth_comp {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ψ : H →* G) (hψ : Continuous ψ) {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W) (hρ : GlobalTheory.PRep.IsSmooth ρ) : GroundTheory.Automorphic.IsSmooth (ρ.comp ψ) := by sorry
