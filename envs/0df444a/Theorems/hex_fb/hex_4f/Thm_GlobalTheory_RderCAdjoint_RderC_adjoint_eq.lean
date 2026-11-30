-- Prove2me | Theorems.hex_fb.hex_4f.Thm_GlobalTheory_RderCAdjoint_RderC_adjoint_eq
-- name    : GlobalTheory.RderCAdjoint.RderC_adjoint_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:28:03.417229+00:00
-- url     : https://prove2.me/theorems/fb4f4664-5395-5399-9bd5-b375ac210e4a
-- title:
--   Rder CAdjoint: Rder C adjoint eq
-- statement:
--   The Rder CAdjoint construction uses the Rder C adjoint eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ComplexDerivativeAdjointOfSkewForm.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ComplexDerivativeAdjointOfSkewForm.lean#L29-L36

import Mathlib
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_aa.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexDerivativeAdjointOfSkewForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.RderCAdjoint
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)

theorem GlobalTheory.RderCAdjoint.RderC_adjoint_eq (τ : D.what₂.Tau) (Z : Matrix (Fin V.rank) (Fin V.rank) ℂ) (φ : GA D V → ℂ) :
    RderC θ V τ ((gramAt D V τ)⁻¹ * Zᴴ * gramAt D V τ) φ =
      -Rder θ V τ ((1 / 2 : ℂ) • (Z + conjAt V τ Z)) φ +
        Complex.I • Rder θ V τ ((1 / (2 * Complex.I)) • (Z - conjAt V τ Z)) φ := by sorry
