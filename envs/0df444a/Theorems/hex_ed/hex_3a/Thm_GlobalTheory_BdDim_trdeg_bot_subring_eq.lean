-- Prove2me | Theorems.hex_ed.hex_3a.Thm_GlobalTheory_BdDim_trdeg_bot_subring_eq
-- name    : GlobalTheory.BdDim.trdeg_bot_subring_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:56:01.570185+00:00
-- url     : https://prove2.me/theorems/ed3a969d-688f-517b-bdf0-6008921c477d
-- title:
--   Bd Dim: trdeg bot subring eq
-- statement:
--   The Bd Dim construction uses the trdeg bot subring eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranscendenceBoundSpecializes.lean#L40-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranscendenceBoundSpecializes.lean#L40-L58

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_cf.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBoundSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open GlobalTheory GlobalTheory.BdDim

theorem GlobalTheory.BdDim.trdeg_bot_subring_eq (K : Type) [Field K] :
    Algebra.trdeg (⊥ : Subring K) K = Algebra.trdeg (⊥ : Subfield K) K := by sorry
