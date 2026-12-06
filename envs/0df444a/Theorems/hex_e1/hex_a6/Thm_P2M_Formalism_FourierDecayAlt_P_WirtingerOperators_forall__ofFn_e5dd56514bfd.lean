-- Prove2me | Theorems.hex_e1.hex_a6.Thm_P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_forall__ofFn_e5dd56514bfd
-- name    : P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_forall__ofFn_e5dd56514bfd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:49:20.23038+00:00
-- url     : https://prove2.me/theorems/e1a6a06f-5d7c-5d27-8df4-146300aa9dc8
-- title:
--   P2 M Formalism Fourier Decay Alt P Wirtinger Operators forall  of Fn e5dd56514bfd: P2 M Formalism Fourier Decay Alt P Wirtinger Operators forall  of Fn e5dd56514bfd
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Wirtinger Operators forall  of Fn e5dd56514bfd construction uses the P2 M Formalism Fourier Decay Alt P Wirtinger Operators forall  of Fn e5dd56514bfd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZOnlyOfParts.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZOnlyOfParts.lean#L87-L92

import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
import Definitions.hex_fa.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnlyOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {k r j : ℕ} (hj : j + 1 ≤ r) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))

theorem P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_forall__ofFn_e5dd56514bfd {α β : Type*} (R : α → β → Prop) : ∀ (n : ℕ) (F : Fin n → α) (G : Fin n → β),
    (∀ i, R (F i) (G i)) → List.Forall₂ R (List.ofFn F) (List.ofFn G)
  := by sorry

alias «Formalism».«FourierDecayAlt».«P».«WirtingerOperators».«forall₂_ofFn» := P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_forall__ofFn_e5dd56514bfd
