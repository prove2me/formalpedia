-- Prove2me | Theorems.hex_f2.hex_02.Thm_GlobalTheory_UniIndexPrime_index_upperUni
-- name    : GlobalTheory.UniIndexPrime.index_upperUni
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:10:21.645636+00:00
-- url     : https://prove2.me/theorems/f2024550-4bcd-5d59-ac51-98cd6a989638
-- title:
--   Uni Index Prime: index upper Uni
-- statement:
--   The Uni Index Prime construction uses the index upper Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsUnitriGlEquiv.lean#L64-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsUnitriGlEquiv.lean#L64-L79

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.UniIndexPrime

theorem GlobalTheory.UniIndexPrime.index_upperUni : ∀ (κ : Type) [CommRing κ] (g k : ℕ), g.Prime → Nat.card κ = g →
    (((Subgroup.closure (upperUni k κ)).index : ℕ) : ℝ) = idxColLoc g k := by sorry
