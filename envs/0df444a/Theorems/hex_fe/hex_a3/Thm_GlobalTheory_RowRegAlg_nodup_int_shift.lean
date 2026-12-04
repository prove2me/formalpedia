-- Prove2me | Theorems.hex_fe.hex_a3.Thm_GlobalTheory_RowRegAlg_nodup_int_shift
-- name    : GlobalTheory.RowRegAlg.nodup_int_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:25:01.094576+00:00
-- url     : https://prove2.me/theorems/fea37a4a-34ce-500a-b5b7-b967946cc218
-- title:
--   Row Reg Alg: nodup int shift
-- statement:
--   The Row Reg Alg construction uses the nodup int shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NodupIntShift.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NodupIntShift.lean#L12-L23

import Mathlib
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcPartsTempered
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_e4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NodupIntShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings GlobalTheory.RowCuspPar
open GlobalTheory GlobalTheory.RowRegAlg

theorem GlobalTheory.RowRegAlg.nodup_int_shift (R : Ranks) (S : Multiset ℂ) (hn : S.Nodup) (hi : ∀ z ∈ S, ∃ n : ℤ, z = (n : ℂ)) :
    S.Nodup ∧ ∀ z ∈ S, ∃ n : ℤ, z = (n : ℂ) + ((R.r : ℂ) - 1) / 2 := by sorry
