-- Prove2me | Theorems.hex_e9.hex_93.Thm_GlobalTheory_Pass_LocDirect_lenMod_span_sUnion_le_of_directed
-- name    : GlobalTheory.Pass.LocDirect.lenMod_span_sUnion_le_of_directed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:13:22.507341+00:00
-- url     : https://prove2.me/theorems/e993fb3e-331a-5e69-8d56-5014efdd03fa
-- title:
--   Loc Direct: len Mod span s Union le of directed
-- statement:
--   The Loc Direct construction uses the len Mod span s Union le of directed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LenModSpanSUnionLeOfDirected.lean#L10-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LenModSpanSUnionLeOfDirected.lean#L10-L42

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthModuloSpanLeOfForallFinset
import Definitions.hex_cf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenModSpanSUnionLeOfDirected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDirect

theorem GlobalTheory.Pass.LocDirect.lenMod_span_sUnion_le_of_directed : ∀ {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    (S : Set (Set M)) (H : Submodule O M) (N : ℕ∞),
    (∀ A ∈ S, ∀ B ∈ S, ∃ C ∈ S, A ⊆ C ∧ B ⊆ C) →
    (∀ A ∈ S, BlochKatoDuality.lenMod (Submodule.span O A) H ≤ N) →
    BlochKatoDuality.lenMod (Submodule.span O (⋃₀ S)) H ≤ N := by sorry
