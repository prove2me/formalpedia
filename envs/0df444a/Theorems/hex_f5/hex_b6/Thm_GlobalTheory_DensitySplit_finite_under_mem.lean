-- Prove2me | Theorems.hex_f5.hex_b6.Thm_GlobalTheory_DensitySplit_finite_under_mem
-- name    : GlobalTheory.DensitySplit.finite_under_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:47:07.297115+00:00
-- url     : https://prove2.me/theorems/f5b6ab32-68c0-5fed-bfb2-060f396a6591
-- title:
--   Density Split: finite under mem
-- statement:
--   The Density Split construction uses the finite under mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullySplitPrimesDensityOne.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullySplitPrimesDensityOne.lean#L11-L25

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.DensitySplit
open Filter Topology Set GroundTheory.Global

theorem GlobalTheory.DensitySplit.finite_under_mem {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∈ T}.Finite := by sorry
