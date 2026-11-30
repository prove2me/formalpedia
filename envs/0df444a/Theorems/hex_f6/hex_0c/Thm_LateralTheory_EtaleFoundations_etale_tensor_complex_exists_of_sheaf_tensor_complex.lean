-- Prove2me | Theorems.hex_f6.hex_0c.Thm_LateralTheory_EtaleFoundations_etale_tensor_complex_exists_of_sheaf_tensor_complex
-- name    : LateralTheory.EtaleFoundations.etale_tensor_complex_exists_of_sheaf_tensor_complex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:23:57.68404+00:00
-- url     : https://prove2.me/theorems/f60c06d8-857f-5ea8-9d7b-efa38ed7aa4a
-- title:
--   Etale Foundations: etale tensor complex exists of sheaf tensor complex
-- statement:
--   The Etale Foundations construction uses the etale tensor complex exists of sheaf tensor complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorComplexExistsOfSheafTensorComplex.lean#L27-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorComplexExistsOfSheafTensorComplex.lean#L27-L52

import Definitions.hex_50.hex_f4.Def_Development_EtaleCohomology_TateTwists_EtaleComplexTensorPairingExists
import Definitions.hex_c0.hex_d0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexExistsOfSheafTensorComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etale_tensor_complex_exists_of_sheaf_tensor_complex (hS : EtaleSheafTensorComplexExists) : EtaleComplexTensorPairingExists := by sorry
