-- Prove2me | Theorems.hex_fd.hex_a0.Thm_GlobalTheory_T_unitaryAdelicQuotientVolume_is_volume
-- name    : GlobalTheory.T.unitaryAdelicQuotientVolume_is_volume
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:52:37.53839+00:00
-- url     : https://prove2.me/theorems/fda0e1d2-b011-5b05-b926-5b1723e6f59a
-- title:
--   T: unitary Adelic Quotient Volume is volume
-- statement:
--   The T construction uses the unitary Adelic Quotient Volume is volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryAdelicQuotientVolumeIsVolumeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryAdelicQuotientVolumeIsVolumeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_40.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryAdelicQuotientVolumeIsVolume
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_a8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryAdelicQuotientVolumeIsVolumeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryAdelicQuotientVolume_is_volume : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (I : Type) [Fintype I] (τ : I → (E →+* ℂ)) (cd : CDHaar) (W : HSpace E), IsCMFam τ → W.SigOK → VolIs cm τ cd W (trueVol cm τ cd W) := by sorry
