-- Prove2me | Theorems.hex_df.hex_e7.Thm_GlobalTheory_CNorm_sUnits_union_sup_finPow_eq_top
-- name    : GlobalTheory.CNorm.sUnits_union_sup_finPow_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:02.25705+00:00
-- url     : https://prove2.me/theorems/dfe732a1-3cd8-5b05-806d-575a0931e5c1
-- title:
--   CNorm: s Units union sup fin Pow eq top
-- statement:
--   The CNorm construction uses the s Units union sup fin Pow eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SUnitsUnionSupPowersEqTopAtPlaces.lean#L10-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SUnitsUnionSupPowersEqTopAtPlaces.lean#L10-L61

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitValuationEqOfAdm
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqPowMulPthPowAdicCompletionUnitStatement
import Definitions.hex_8a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsUnionSupPowersEqTopAtPlaces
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
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.sUnits_union_sup_finPow_eq_top :
    ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))] (S T : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → AdmP p F S → Disjoint S T → (∀ v ∈ T, ∃ u ∈ sUnits F S, u ∉ powSub p (algebraMap F (v.adicCompletion F)) ∧ ∀ v' ∈ T, v' ≠ v → u ∈ powSub p (algebraMap F (v'.adicCompletion F))) → sUnits F (S ∪ T) ⊔ finPow p F T = ⊤ := by sorry
