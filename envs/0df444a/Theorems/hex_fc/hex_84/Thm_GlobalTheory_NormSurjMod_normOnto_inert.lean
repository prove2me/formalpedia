-- Prove2me | Theorems.hex_fc.hex_84.Thm_GlobalTheory_NormSurjMod_normOnto_inert
-- name    : GlobalTheory.NormSurjMod.normOnto_inert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:48:49.431807+00:00
-- url     : https://prove2.me/theorems/fc841a73-3243-5c3f-8fe5-f999ec1466e7
-- title:
--   Norm Surj Mod: norm Onto inert
-- statement:
--   The Norm Surj Mod construction uses the norm Onto inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L105-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L105-L128

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormSurjMod
variable {R : Type} [CommRing R]

theorem GlobalTheory.NormSurjMod.normOnto_inert (σ : R →+* R) (hσ : ∀ a, σ (σ a) = a) (P : Ideal R) (hP : P.IsMaximal)
    (hfin : Finite (R ⧸ P)) (hstab : P.comap σ = P) (hne : ∃ b, σ b - b ∉ P) : NormOnto σ P := by sorry
