-- Prove2me | Theorems.hex_e2.hex_ef.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_AAop_sum
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.AAop_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:56:13.563572+00:00
-- url     : https://prove2.me/theorems/e2ef45e0-b235-54df-bcd7-6e2af06b7b04
-- title:
--   Partial Bessel Properness: AAop sum
-- statement:
--   The Partial Bessel Properness construction uses the AAop sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L484-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L484-L490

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

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.AAop_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (m : ℕ) (hm : m ≤ n) (u : ℂ)
    (f : B.Mat k n → E) (g : B.Mat k n) :
    C3.AAop k n m hm u f g = ∑ c : Fin m → Fin (2 * n + k + 1),
      cfA m hm g c • qminorOp (EabH (Hpk k n)) (C3.xR k n m hm) c u f g := by sorry
