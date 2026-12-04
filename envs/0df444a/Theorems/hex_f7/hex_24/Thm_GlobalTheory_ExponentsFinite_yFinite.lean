-- Prove2me | Theorems.hex_f7.hex_24.Thm_GlobalTheory_ExponentsFinite_yFinite
-- name    : GlobalTheory.ExponentsFinite.yFinite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:15:53.766156+00:00
-- url     : https://prove2.me/theorems/f724b876-2098-5c28-8cb9-fadac436b6f2
-- title:
--   Exponents Finite: y Finite
-- statement:
--   The Exponents Finite construction uses the y Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelConstantExponentsFinite.lean#L85-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelConstantExponentsFinite.lean#L85-L126

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelConstantExponentsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder Pointwise
open GlobalTheory GlobalTheory.ExponentsFinite

theorem GlobalTheory.ExponentsFinite.yFinite : ∀ (D : D7) (γ₀ : IsoK D) (k : KapChoice γ₀), k.YFinite := by sorry
