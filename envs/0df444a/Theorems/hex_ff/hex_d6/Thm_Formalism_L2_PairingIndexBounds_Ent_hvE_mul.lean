-- Prove2me | Theorems.hex_ff.hex_d6.Thm_Formalism_L2_PairingIndexBounds_Ent_hvE_mul
-- name    : Formalism.L2.PairingIndexBounds.Ent.hvE_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:02:01.870654+00:00
-- url     : https://prove2.me/theorems/ffd6bb50-9132-5d77-ae45-2dcc54fd25db
-- title:
--   Ent: hv E mul
-- statement:
--   The Ent construction uses the hv E mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/YVMapRowAct.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/YVMapRowAct.lean#L32-L40

import Definitions.hex_19.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FinalTheorems
import Definitions.hex_c1.hex_5a.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_YVMapRowAct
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
variable {A A' : Type*} [CommRing A] [CommRing A']

theorem Formalism.L2.PairingIndexBounds.Ent.hvE_mul {n : ℕ} (g : Matrix (Fin n) (Fin n) A) (x : Fin n → ℕ → A) (y : Matrix (Fin n) (Fin n) A) (c : ℕ) (h : Fin c → ℕ)
    (hh : ∀ k, h k ≤ n) : hvE x (g * y) c h hh = hvE (mulC g.transpose x) y c h hh := by sorry
