-- Prove2me | Theorems.hex_dc.hex_e8.Thm_GlobalTheory_CompanionTheory_Tf_Loc_normGL_mem_unitGL
-- name    : GlobalTheory.CompanionTheory.Tf.Loc.normGL_mem_unitGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:18:07.205966+00:00
-- url     : https://prove2.me/theorems/dce8a9ae-d4c4-5539-8da8-77ee95eb82ed
-- title:
--   Loc: norm GL mem unit GL
-- statement:
--   The Loc construction uses the norm GL mem unit GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSecondProperty.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSecondProperty.lean#L30-L40

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_54.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSecondProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Tf GlobalTheory.CompanionTheory.Tf.Loc

theorem GlobalTheory.CompanionTheory.Tf.Loc.normGL_mem_unitGL {k E : Type} [Field k] [Field E] [ValuativeRel E] [Algebra k E] {n : ℕ}
    (σ : E ≃ₐ[k] E)
    (hστ : ∀ (τ : E ≃ₐ[k] E) (g : GL (Fin n) E),
      sigmaGL τ g ∈ unitGL (n := Fin n) E ↔ g ∈ unitGL (n := Fin n) E)
    {u : GL (Fin n) E} (hu : u ∈ unitGL (n := Fin n) E) :
    normGL σ u ∈ unitGL (n := Fin n) E := by sorry
