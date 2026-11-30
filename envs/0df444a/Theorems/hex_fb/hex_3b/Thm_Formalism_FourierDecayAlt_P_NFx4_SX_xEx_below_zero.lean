-- Prove2me | Theorems.hex_fb.hex_3b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_xEx_below_zero
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.xEx_below_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:48:37.12388+00:00
-- url     : https://prove2.me/theorems/fb3b3bd3-0f27-5546-8786-e14edd58ab5f
-- title:
--   SX: x Ex below zero
-- statement:
--   The SX construction uses the x Ex below zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1867-L1871
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1867-L1871

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.P.NFx4.SX.xEx_below_zero {l m : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hlm : l ≠ m) {τ ρ : M.Ty P} (h : M.Up P m τ ρ) :
    M.xEx P {m} τ (-(M.rho P ρ l : ℂ)) = 0 := by sorry
