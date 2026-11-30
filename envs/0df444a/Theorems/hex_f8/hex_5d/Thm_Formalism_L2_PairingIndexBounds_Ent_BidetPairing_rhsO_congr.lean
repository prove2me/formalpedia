-- Prove2me | Theorems.hex_f8.hex_5d.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_rhsO_congr
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.rhsO_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:29.539593+00:00
-- url     : https://prove2.me/theorems/f85d7517-7e39-54cf-b363-aa0ecefcd96b
-- title:
--   Bidet Pairing: rhs O congr
-- statement:
--   The Bidet Pairing construction uses the rhs O congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L469-L475
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L469-L475

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.rhsO_congr (A : Type) [CommRing A] (n : ℕ) (μ : Fin n → ℕ) (c : ℕ) (x x' : Fin n → ℕ → A)
    (I : ∀ k : Fin c, Fin (n - colH μ k.val) → Fin n) (hx : ∀ a i, i < n → x a i = x' a i) :
    rhsO A n μ c x I = rhsO A n μ c x' I := by sorry
