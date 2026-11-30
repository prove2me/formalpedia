-- Prove2me | Theorems.hex_f9.hex_cf.Thm_GlobalTheory_PMonE_LangIsogenyConstruction_lang_span
-- name    : GlobalTheory.PMonE.LangIsogenyConstruction.lang_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T18:38:40.278268+00:00
-- url     : https://prove2.me/theorems/f9cf911d-70e6-4d0e-a4de-d5d4ce841718
-- title:
--   Lang Isogeny Construction: lang span
-- statement:
--   The Lang Isogeny Construction construction uses the lang span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LangXRoot.lean#L89-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LangXRoot.lean#L89-L211

import Mathlib
import Definitions.hex_83.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangXRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PMonE GlobalTheory.PMonE.LangIsogenyConstruction
open Polynomial
variable {k V : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]

theorem GlobalTheory.PMonE.LangIsogenyConstruction.lang_span [FiniteDimensional k V] (q : ℕ) (hq : 1 < q) (F : V →+ V)
    (hF : ∀ (a : k) (v : V), F (a • v) = a ^ q • F v) (hinj : Function.Injective F) :
    Submodule.span k {v : V | F v = v} = ⊤ := by sorry
