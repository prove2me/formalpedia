-- Prove2me | Theorems.hex_e6.hex_03.Thm_GlobalTheory_LeviBlockCentre_sigma_sigma
-- name    : GlobalTheory.LeviBlockCentre.sigma_sigma
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:20:01.83326+00:00
-- url     : https://prove2.me/theorems/e603edfa-c97f-5c6d-9bfc-e60a5f49e95a
-- title:
--   Levi Block Centre: sigma sigma
-- statement:
--   The Levi Block Centre construction uses the sigma sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviBlockCentreMemStandardParabolic.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviBlockCentreMemStandardParabolic.lean#L16-L19

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockCentreMemStandardParabolic
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
noncomputable section
open Matrix
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.LeviBlockCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}

theorem GlobalTheory.LeviBlockCentre.sigma_sigma (hσ : IsCMExt F E σ) (x : E) : σ (σ x) = x := by sorry
