-- Prove2me | Theorems.hex_fd.hex_26.Thm_GlobalTheory_CMPrimeIdele_exists_placeIdem
-- name    : GlobalTheory.CMPrimeIdele.exists_placeIdem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:56:49.866284+00:00
-- url     : https://prove2.me/theorems/fd26bea4-ccc0-5534-b637-6aa1d0ef2741
-- title:
--   CMPrime Idele: exists place Idem
-- statement:
--   The CMPrime Idele construction uses the exists place Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsPrimeIdemOfComp.lean#L208-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsPrimeIdemOfComp.lean#L208-L210

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}

theorem GlobalTheory.CMPrimeIdele.exists_placeIdem (v : HeightOneSpectrum (𝓞 F)) : ∃ ε, IsPlaceIdem F v ε := by sorry
