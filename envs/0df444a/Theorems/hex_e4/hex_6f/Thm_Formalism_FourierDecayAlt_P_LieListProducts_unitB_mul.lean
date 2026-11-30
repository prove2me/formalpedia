-- Prove2me | Theorems.hex_e4.hex_6f.Thm_Formalism_FourierDecayAlt_P_LieListProducts_unitB_mul
-- name    : Formalism.FourierDecayAlt.P.LieListProducts.unitB_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:47:48.928979+00:00
-- url     : https://prove2.me/theorems/e46fff11-db4b-4aa7-8c60-9d7f5a17a76b
-- title:
--   Lie List Products: unit B mul
-- statement:
--   The Lie List Products construction uses the unit B mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LieListProducts.lean#L159-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LieListProducts.lean#L159-L167

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_83.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieListProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.LieListProducts

theorem Formalism.FourierDecayAlt.P.LieListProducts.unitB_mul {n m : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (Bs : Fin m → Fin n → ℂ)
    (ho : ∀ a b, herm H (Bs a) (Bs b) = if a = b then 1 else 0) (a b c d : Fin m) :
    unitB H Bs a b * unitB H Bs c d = if b = c then unitB H Bs a d else 0 := by sorry
