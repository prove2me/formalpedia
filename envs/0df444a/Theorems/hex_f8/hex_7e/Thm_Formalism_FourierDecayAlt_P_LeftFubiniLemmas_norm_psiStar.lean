-- Prove2me | Theorems.hex_f8.hex_7e.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_norm_psiStar
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.norm_psiStar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:12:04.194352+00:00
-- url     : https://prove2.me/theorems/f87ef926-6c88-5be9-bd1b-27edd276640c
-- title:
--   Left Fubini Lemmas: norm psi Star
-- statement:
--   The Left Fubini Lemmas construction uses the norm psi Star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpNormPiLe.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpNormPiLe.lean#L20-L23

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_36.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpNormPiLe
import Theorems.hex_38.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux10_norm_psiStar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.norm_psiStar (σ : Equiv.Perm (Fin p)) (z z' : Fin (2 * (p + 0 + ρ) + k + 1) → ℂ) (ξ : U.Xi k p 0 ρ σ) :
    ‖U.psiStar k ρ σ z z' ξ‖ = 1 := by sorry
