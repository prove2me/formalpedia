-- Prove2me | Theorems.hex_fa.hex_8e.Thm_GlobalTheory_AdaptedExists_form_mulVec
-- name    : GlobalTheory.AdaptedExists.form_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:25:38.294877+00:00
-- url     : https://prove2.me/theorems/fa8e9920-fef9-5931-bfff-950cd3170412
-- title:
--   Adapted Exists: form mul Vec
-- statement:
--   The Adapted Exists construction uses the form mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L25-L28

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists
variable {E : Type} [Field E] [StarRing E] {n : ℕ}

theorem GlobalTheory.AdaptedExists.form_mulVec {k l : Type} [Fintype k] [Fintype l] (J : Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n) k E)
    (B : Matrix (Fin n) l E) (x : k → E) (y : l → E) :
    star (A *ᵥ x) ⬝ᵥ (J *ᵥ (B *ᵥ y)) = star x ⬝ᵥ ((Aᴴ * J * B) *ᵥ y) := by sorry
