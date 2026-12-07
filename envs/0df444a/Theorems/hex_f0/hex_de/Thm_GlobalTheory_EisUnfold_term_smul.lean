-- Prove2me | Theorems.hex_f0.hex_de.Thm_GlobalTheory_EisUnfold_term_smul
-- name    : GlobalTheory.EisUnfold.term_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:32:47.011255+00:00
-- url     : https://prove2.me/theorems/f0de8c31-2b8f-5a54-95d4-6d22fca31f39
-- title:
--   Eis Unfold: term smul
-- statement:
--   The Eis Unfold construction uses the term smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VecLineOneLeVecLine.lean#L156-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VecLineOneLeVecLine.lean#L156-L159

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinResidueHolomorphicRegion
import Definitions.hex_e2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightInvariantUnderStabilizer
import Definitions.hex_4c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSettingHeightContinuous
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_c1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecLineOneLeVecLine
import Theorems.hex_c7.hex_01.Thm_Formalism_L2_Col_BiPair_term_smul
import Theorems.hex_65.hex_08.Thm_Formalism_L2_Col_ClsKer_term_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisUnfold
open GlobalTheory.EisMidHt (adVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
variable {r : ℕ} {X Y : Matrix (Fin n) (Fin (r + 1)) E} {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)}
  {h : GAd σ J → ℝ} (hS : HidaSetting σ J X Y L a h)
include hS

theorem GlobalTheory.EisUnfold.term_smul (e : ℂ) (γ : ratPts σ J) (q : Lines σ J X) (g : GAd σ J) : term X h e (γ • q) (γ.1 * g) = term X h e q g := by sorry
