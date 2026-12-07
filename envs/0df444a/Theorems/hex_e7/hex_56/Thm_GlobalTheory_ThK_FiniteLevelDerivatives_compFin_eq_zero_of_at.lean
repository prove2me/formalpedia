-- Prove2me | Theorems.hex_e7.hex_56.Thm_GlobalTheory_ThK_FiniteLevelDerivatives_compFin_eq_zero_of_at
-- name    : GlobalTheory.ThK.FiniteLevelDerivatives.compFin_eq_zero_of_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:11:11.698745+00:00
-- url     : https://prove2.me/theorems/e756762c-31ca-56df-8056-1f567d14fdf7
-- title:
--   Finite Level Derivatives: comp Fin eq zero of at
-- statement:
--   The Finite Level Derivatives construction uses the comp Fin eq zero of at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompFinEqZeroOfAt.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompFinEqZeroOfAt.lean#L13-L26

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FiniteLevelDerivatives
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.FiniteLevelDerivatives.compFin_eq_zero_of_at {x : AE F E} (hx : At (evI F) x) (v : HeightOneSpectrum (𝓞 F)) : compFin F E v x = 0 := by sorry
