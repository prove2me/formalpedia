-- Prove2me | Theorems.hex_f9.hex_e3.Thm_P2M_GlobalTheory_T_lenMod_span_sUnion_le_of_directed__34dbd2e41cc3
-- name    : P2M_GlobalTheory_T_lenMod_span_sUnion_le_of_directed__34dbd2e41cc3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:12:56.383015+00:00
-- url     : https://prove2.me/theorems/f9e395a2-2cb9-55bb-9992-41c4146f8669
-- title:
--   P2 M Global Theory T len Mod span s Union le of directed  34dbd2e41cc3: P2 M Global Theory T len Mod span s Union le of directed  34dbd2e41cc3
-- statement:
--   The P2 M Global Theory T len Mod span s Union le of directed  34dbd2e41cc3 construction uses the P2 M Global Theory T len Mod span s Union le of directed  34dbd2e41cc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LenModSpanSUnionLeOfDirectedStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LenModSpanSUnionLeOfDirectedStatement.lean#L8-L9

import Mathlib
import Definitions.hex_cf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenModSpanSUnionLeOfDirected
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_d7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenModSpanSUnionLeOfDirectedStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_lenMod_span_sUnion_le_of_directed__34dbd2e41cc3 : ∀ {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] (S : Set (Set M)) (H : Submodule O M) (N : ℕ∞), (∀ A ∈ S, ∀ B ∈ S, ∃ C ∈ S, A ⊆ C ∧ B ⊆ C) → (∀ A ∈ S, BlochKatoDuality.lenMod (Submodule.span O A) H ≤ N) → BlochKatoDuality.lenMod (Submodule.span O (⋃₀ S)) H ≤ N := by sorry

alias «GlobalTheory».«T».«lenMod_span_sUnion_le_of_directed'» := P2M_GlobalTheory_T_lenMod_span_sUnion_le_of_directed__34dbd2e41cc3
