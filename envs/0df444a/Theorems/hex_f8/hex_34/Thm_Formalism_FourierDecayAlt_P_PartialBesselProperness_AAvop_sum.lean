-- Prove2me | Theorems.hex_f8.hex_34.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_AAvop_sum
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.AAvop_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:56:19.80561+00:00
-- url     : https://prove2.me/theorems/f834369a-99fc-5a7b-9392-60c9f28fe08a
-- title:
--   Partial Bessel Properness: AAvop sum
-- statement:
--   The Partial Bessel Properness construction uses the AAvop sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L492-L498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L492-L498

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CapelliWordSumExpansion

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.AAvop_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (m : ℕ) (hm : m ≤ n) (ell : ℂ)
    (f : B.Mat k n → E) (g : B.Mat k n) :
    C3.AAvop k n m hm ell f g = ∑ c : Fin m → Fin (2 * n + k + 1),
      cfV m hm g c • qminorOp (EabH (Hpk k n)) c (C3.sR k n m hm) (ell + (m : ℂ) - 1) f g := by sorry
