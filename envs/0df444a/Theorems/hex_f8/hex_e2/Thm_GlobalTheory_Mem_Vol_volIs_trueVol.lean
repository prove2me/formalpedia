-- Prove2me | Theorems.hex_f8.hex_e2.Thm_GlobalTheory_Mem_Vol_volIs_trueVol
-- name    : GlobalTheory.Mem.Vol.volIs_trueVol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:06:53.509883+00:00
-- url     : https://prove2.me/theorems/f8e25049-eb91-5152-a8dd-7cfa6edcbde0
-- title:
--   Vol: vol Is true Vol
-- statement:
--   The Vol construction uses the vol Is true Vol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryAdelicQuotientVolumeIsVolume.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryAdelicQuotientVolumeIsVolume.lean#L14-L28

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_33.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEqStatement
import Definitions.hex_f3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnitaryAdelicVolumeMeasureStatement
import Definitions.hex_1a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSetPosFinite
import Definitions.hex_1d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotientStatement
import Definitions.hex_40.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryAdelicQuotientVolumeIsVolume
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Vol

theorem GlobalTheory.Mem.Vol.volIs_trueVol : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (I : Type) [Fintype I] (τ : I → (E →+* ℂ)) (cd : CDHaar) (W : HSpace E), IsCMFam τ → W.SigOK → VolIs cm τ cd W (trueVol cm τ cd W) := by sorry
