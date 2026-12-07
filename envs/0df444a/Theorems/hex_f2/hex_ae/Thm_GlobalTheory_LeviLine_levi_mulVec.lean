-- Prove2me | Theorems.hex_f2.hex_ae.Thm_GlobalTheory_LeviLine_levi_mulVec
-- name    : GlobalTheory.LeviLine.levi_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:37:22.133558+00:00
-- url     : https://prove2.me/theorems/f2ae5fb4-a0d8-5372-8a70-06153e08eedf
-- title:
--   Levi Line: levi mul Vec
-- statement:
--   The Levi Line construction uses the levi mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneLocalFactor.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneLocalFactor.lean#L47-L50

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_66.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinity
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LeviLine
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
variable (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)

theorem GlobalTheory.LeviLine.levi_mulVec (x y : Fin n → R) (t s : R) (z : Fin n → R) :
    levi c J x y t s *ᵥ z = z + ((t - 1) * sf c J z y) • x - ((s - 1) * sf c J z x) • y := by sorry
