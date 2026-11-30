-- Prove2me | Theorems.hex_fc.hex_b8.Thm_GlobalTheory_St_G_Dual_prV_hR
-- name    : GlobalTheory.St.G.Dual.prV_hR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:08:53.836135+00:00
-- url     : https://prove2.me/theorems/fcb82549-6c92-59cd-bc98-21df54f98b9a
-- title:
--   Dual: pr V h R
-- statement:
--   The Dual construction uses the pr V h R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DualLatticeLocalCharacterization.lean#L272-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DualLatticeLocalCharacterization.lean#L272-L277

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlaceStatement
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Dual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]

theorem GlobalTheory.St.G.Dual.prV_hR (v : HeightOneSpectrum (𝓞 F)) (a : Fin n → E) (x : Fin n → E ⊗[F] Ad F) :
    prV (E := E) v (hR σ J (Ad F) (fun i => inclE (F := F) (Ad F) (a i)) x) =
      hR σ J (v.adicCompletion F) (fun i => inclE (F := F) (v.adicCompletion F) (a i)) (prVec v x) := by sorry
