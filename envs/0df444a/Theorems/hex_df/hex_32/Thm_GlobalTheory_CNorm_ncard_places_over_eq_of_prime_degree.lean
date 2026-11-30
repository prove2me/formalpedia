-- Prove2me | Theorems.hex_df.hex_32.Thm_GlobalTheory_CNorm_ncard_places_over_eq_of_prime_degree
-- name    : GlobalTheory.CNorm.ncard_places_over_eq_of_prime_degree
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:28:56.420686+00:00
-- url     : https://prove2.me/theorems/df329a0e-b9f1-42e1-a1b3-12da87192a18
-- title:
--   CNorm: ncard places over eq of prime degree
-- statement:
--   The CNorm construction uses the ncard places over eq of prime degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NcardPlacesOverEqOfPrimeDegree.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NcardPlacesOverEqOfPrimeDegree.lean#L8-L40

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_0e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NcardPlacesOverEqOfPrimeDegree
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

theorem GlobalTheory.CNorm.ncard_places_over_eq_of_prime_degree :
    ∀ (p : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      [IsGalois F E], p.Prime → Module.finrank F E = p →
      ∀ (v : HeightOneSpectrum (𝓞 F)) (w w' : HeightOneSpectrum (𝓞 E)), w ≠ w' →
        w.under (𝓞 F) = v → w'.under (𝓞 F) = v →
        Set.ncard {u : HeightOneSpectrum (𝓞 E) | u.under (𝓞 F) = v} = p := by sorry
