-- Prove2me | Theorems.hex_f8.hex_74.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EquidistributedConjugates_conjEmb_apply
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EquidistributedConjugates.conjEmb_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:16:20.643599+00:00
-- url     : https://prove2.me/theorems/f874cc48-b0f9-4b6f-a94a-21e0c331bc67
-- title:
--   Equidistributed Conjugates: conj Emb apply
-- statement:
--   The Equidistributed Conjugates construction uses the conj Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/EquidistributedConjugates.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/EquidistributedConjugates.lean#L42-L43

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_43.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_EquidistributedConjugates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EquidistributedConjugates
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open scoped nonZeroDivisors

theorem GlobalTheory.IndefiniteRowSideFullHecke.EquidistributedConjugates.conjEmb_apply (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) (y : M) :
    conjEmb M ρ y = (starRingEnd ℂ) (ρ y) := by sorry
