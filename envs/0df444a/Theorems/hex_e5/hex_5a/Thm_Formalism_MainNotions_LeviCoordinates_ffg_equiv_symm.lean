-- Prove2me | Theorems.hex_e5.hex_5a.Thm_Formalism_MainNotions_LeviCoordinates_ffg_equiv_symm
-- name    : Formalism.MainNotions.LeviCoordinates.ffg_equiv_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:21:28.335485+00:00
-- url     : https://prove2.me/theorems/e55ac4d8-f262-54d8-ae9d-02df642c51d7
-- title:
--   Levi Coordinates: ffg equiv symm
-- statement:
--   The Levi Coordinates construction uses the ffg equiv symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L53-L59

import Definitions.hex_be.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfHasInfChar
import Definitions.hex_fc.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfgZeroOfInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {n : ℕ} {ε : Fin n → Bool}

theorem Formalism.MainNotions.LeviCoordinates.ffg_equiv_symm {H' H : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (h : ffg_Equiv ε σ' σ) : ffg_Equiv ε σ σ' := by sorry
