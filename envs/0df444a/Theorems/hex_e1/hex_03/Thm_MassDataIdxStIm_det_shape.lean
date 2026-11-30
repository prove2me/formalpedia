-- Prove2me | Theorems.hex_e1.hex_03.Thm_MassDataIdxStIm_det_shape
-- name    : MassDataIdxStIm.det_shape
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:02:08.655246+00:00
-- url     : https://prove2.me/theorems/e1036771-9279-4727-9428-026260e98e2f
-- title:
--   Mass Data Idx St Im: det shape
-- statement:
--   The Mass Data Idx St Im construction uses the det shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSGIffFlags.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSGIffFlags.lean#L24-L39

import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_6f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni isUpUni_inv isUpUni_det)
variable {A : Type} [CommRing A] {r k : ℕ}

theorem MassDataIdxStIm.det_shape {x : Matrix (Idx r k) (Idx r k) A} (h11 : IsUpUni (b11 x)) (h33 : IsUpUni (b33 x))
    (h21 : b21 x = 0) (h31 : b31 x = 0) (h32 : b32 x = 0) (h : Matrix (Fin k) (Fin k) A)
    (h22 : b22 x = midEmb h) : x.det = h.det := by sorry
