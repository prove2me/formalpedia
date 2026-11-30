-- Prove2me | Theorems.hex_df.hex_25.Thm_GlobalTheory_SignChar_pairing_zero_left
-- name    : GlobalTheory.SignChar.pairing_zero_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:35:49.014044+00:00
-- url     : https://prove2.me/theorems/df25b1a9-8add-4877-abb2-0bbbac0c3b90
-- title:
--   Sign Char: pairing zero left
-- statement:
--   The Sign Char construction uses the pairing zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/PairingNsmulRight.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/PairingNsmulRight.lean#L19-L25

import Mathlib
import Definitions.hex_ea.hex_de.Def_ReciprocityTheory_DualLattices_EvenTwoEvaluationSign
import Definitions.hex_30.hex_25.Def_ReciprocityTheory_DualLattices_IsPairingValueAddRight
import Definitions.hex_35.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PairingNsmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2
noncomputable section
open GlobalTheory
open GlobalTheory.SignChar
variable {R₀ : Type} [CommRing R₀]
variable (B : BX R₀) {R : LAlg R₀}

theorem GlobalTheory.SignChar.pairing_zero_left (N : ℕ) (y : B.G R) (hy : N • y = 0) : B.IsPairing N 0 y 1 := by sorry
