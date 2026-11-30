-- Prove2me | Theorems.hex_e5.hex_24.Thm_LateralTheory_EtaleFoundations_etale_tensor_complex_acyclic_of_locally_exact_flat
-- name    : LateralTheory.EtaleFoundations.etale_tensor_complex_acyclic_of_locally_exact_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:22:42.586156+00:00
-- url     : https://prove2.me/theorems/e5241a7e-e699-42c8-aafc-4e26b6a39a0b
-- title:
--   Etale Foundations: etale tensor complex acyclic of locally exact flat
-- statement:
--   The Etale Foundations construction uses the etale tensor complex acyclic of locally exact flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleShortComplexExactIffLocallySurjectiveOnKern.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleShortComplexExactIffLocallySurjectiveOnKern.lean#L21-L25

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_00.hex_fb.Def_Development_EtaleCohomology_TateTwists_EtaleTensorAcyclicOfFlatBounded
import Definitions.hex_f7.hex_10.Def_Development_EtaleCohomology_TateTwists_EtaleShortComplexExactIffLocallySurjectiveOnKern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etale_tensor_complex_acyclic_of_locally_exact_flat (hE : EtaleShortComplexExactIffLocallySurjectiveOnKernel) (hS : EtaleTensorComplexLocallyExactOfFlatBounded) :
    EtaleTensorAcyclicOfFlatBounded := by sorry
