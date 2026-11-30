-- Prove2me | Theorems.hex_fb.hex_85.Thm_PositivityTheory_RgBcC_RealD_Intw_algHom
-- name    : PositivityTheory.RgBcC.RealD.Intw.algHom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:14:08.773811+00:00
-- url     : https://prove2.me/theorems/fb85251c-eb5c-5b40-87cb-827c6ec77759
-- title:
--   Intw: alg Hom
-- statement:
--   The Intw construction uses the alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/FirstSubSecondLeviFamily.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/FirstSubSecondLeviFamily.lean#L90-L96

import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_6e.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (π : V →ₗ[ℂ] W)
variable {π}

theorem PositivityTheory.RgBcC.RealD.Intw.algHom {X : Type} (φ : FreeAlgebra ℂ X →ₐ[ℂ] Module.End ℂ V) (ψ : FreeAlgebra ℂ X →ₐ[ℂ] Module.End ℂ W)
    (h : ∀ p, Intw π (φ (FreeAlgebra.ι ℂ p)) (ψ (FreeAlgebra.ι ℂ p))) (z : FreeAlgebra ℂ X) : Intw π (φ z) (ψ z) := by sorry
