-- Prove2me | Theorems.hex_fb.hex_17.Thm_PositivityTheory_Rg_DzCount_L5_unipotent_radical_ne_bot
-- name    : PositivityTheory.Rg.DzCount.L5.unipotent_radical_ne_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:24:20.128913+00:00
-- url     : https://prove2.me/theorems/fb176963-b7cf-55c9-aca3-90356f78c729
-- title:
--   L5: unipotent radical ne bot
-- statement:
--   The L5 construction uses the unipotent radical ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/ExistsLiftUnipotentRadical.lean#L56-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/ExistsLiftUnipotentRadical.lean#L56-L76

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_e9.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ExistsLiftUnipotentRadical
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
open PositivityTheory.Rg.DzCount.L5
variable {R : Type} [CommRing R] {s N : ℕ} {d : Fin s → ℕ} {e : (Σ a, Fin (d a)) ≃ Fin N}

theorem PositivityTheory.Rg.DzCount.L5.unipotent_radical_ne_bot {K : Type} [Field K] (h : ∃ i j, blk e i < blk e j) : unipRad K e ≠ ⊥ := by sorry
