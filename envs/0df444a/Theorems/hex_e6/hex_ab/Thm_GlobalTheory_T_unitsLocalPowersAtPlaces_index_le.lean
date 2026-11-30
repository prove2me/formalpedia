-- Prove2me | Theorems.hex_e6.hex_ab.Thm_GlobalTheory_T_unitsLocalPowersAtPlaces_index_le
-- name    : GlobalTheory.T.unitsLocalPowersAtPlaces_index_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:03:43.844913+00:00
-- url     : https://prove2.me/theorems/e6ab817a-9540-5e80-9573-4299c51fe23f
-- title:
--   T: units Local Powers At Places index le
-- statement:
--   The T construction uses the units Local Powers At Places index le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/UnitsLocalPowersAtPlacesIndexLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/UnitsLocalPowersAtPlacesIndexLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsLocalPowersAtPlacesIndexLe
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_b3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsLocalPowersAtPlacesIndexLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitsLocalPowersAtPlaces_index_le : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (S : Finset (HeightOneSpectrum (𝓞 F))), 0 < p → (finPow p F S).index ≠ 0 ∧ (finPow p F S).index ≤ p ^ (2 * (S.card + Fintype.card (InfinitePlace F))) := by sorry
