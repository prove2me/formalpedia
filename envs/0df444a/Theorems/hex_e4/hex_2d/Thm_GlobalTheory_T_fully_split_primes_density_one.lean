-- Prove2me | Theorems.hex_e4.hex_2d.Thm_GlobalTheory_T_fully_split_primes_density_one
-- name    : GlobalTheory.T.fully_split_primes_density_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:33:15.737653+00:00
-- url     : https://prove2.me/theorems/e42d03c3-afd8-555f-8420-bed7b0dace63
-- title:
--   T: fully split primes density one
-- statement:
--   The T construction uses the fully split primes density one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullySplitPrimesDensityOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullySplitPrimesDensityOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fully_split_primes_density_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], IsGalois ℚ E → ∀ T : Finset (HeightOneSpectrum (𝓞 F)), NumberField.Set.HasDirichletDensity {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∉ T ∧ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.SplitsFully E (w.under (𝓞 F))} 1 := by sorry
