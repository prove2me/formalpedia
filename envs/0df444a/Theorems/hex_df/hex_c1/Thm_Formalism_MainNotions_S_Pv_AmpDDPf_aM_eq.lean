-- Prove2me | Theorems.hex_df.hex_c1.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_aM_eq
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.aM_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:48:25.474675+00:00
-- url     : https://prove2.me/theorems/dfc12616-83a7-582b-ae78-4552fd55bc52
-- title:
--   Amp DDPf: a M eq
-- statement:
--   The Amp DDPf construction uses the a M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/IntegralRankOneProd.lean#L60-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/IntegralRankOneProd.lean#L60-L75

import Definitions.hex_e6.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NormPiLeOne
import Definitions.hex_d1.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_IntegralRankOneProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.B7.properFD
variable {H Wp : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp]

theorem Formalism.MainNotions.S.Pv.AmpDDPf.aM_eq (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ)
    (π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp))
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) (w0 v : H) (ξ : Wp)
    {t : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ht : t ∈ UH (Hpk k r)) {p1 : Mt k r × Mt k r}
    (hp1 : Matrix.of p1.1 ∈ UWset k r z) (hp2 : Matrix.of p1.2 ∈ Nset k r) :
    aM z c π σ w0 v ξ (t : Mt k r) p1 = aVec z c π σ w0 v ξ t p1 := by sorry
