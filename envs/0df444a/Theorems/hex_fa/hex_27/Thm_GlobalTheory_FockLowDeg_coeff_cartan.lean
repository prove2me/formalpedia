-- Prove2me | Theorems.hex_fa.hex_27.Thm_GlobalTheory_FockLowDeg_coeff_cartan
-- name    : GlobalTheory.FockLowDeg.coeff_cartan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:09:19.701679+00:00
-- url     : https://prove2.me/theorems/fa27e5a5-487b-5a48-a74b-651f6899d478
-- title:
--   Fock Low Deg: coeff cartan
-- statement:
--   The Fock Low Deg construction uses the coeff cartan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterComponentDegreeLowerBound.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterComponentDegreeLowerBound.lean#L25-L36

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FockLowDeg
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.FockLowDeg.coeff_cartan {P Q R S : ℕ} (a : Ix P Q) (β : Ln P Q R S →₀ ℕ) (f : Pol P Q R S) :
    coeff β (fockAct1 P Q R S (Eab a a) f) = cartanVal a β * coeff β f := by sorry
