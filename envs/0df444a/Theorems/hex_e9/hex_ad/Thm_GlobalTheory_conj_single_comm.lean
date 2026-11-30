-- Prove2me | Theorems.hex_e9.hex_ad.Thm_GlobalTheory_conj_single_comm
-- name    : GlobalTheory.conj_single_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:36:07.874593+00:00
-- url     : https://prove2.me/theorems/e9ad1bb9-ce4a-517d-88bd-92f0992cb4f3
-- title:
--   Global Theory: conj single comm
-- statement:
--   The Global Theory construction uses the conj single comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothVectorsDiscreteSeriesGlModule.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothVectorsDiscreteSeriesGlModule.lean#L26-L33

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_18.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexifiedDerivedActionLieHomGramAdjointStatement
import Definitions.hex_e0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothVectorsDiscreteSeriesGlModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory

theorem GlobalTheory.conj_single_comm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : IsUnit Q) (a b c d : Fin n) :
    (Q⁻¹ * Matrix.single a b 1 * Q) * (Q⁻¹ * Matrix.single c d 1 * Q) -
      (Q⁻¹ * Matrix.single c d 1 * Q) * (Q⁻¹ * Matrix.single a b 1 * Q) =
    (if b = c then Q⁻¹ * Matrix.single a d 1 * Q else 0) -
      (if d = a then Q⁻¹ * Matrix.single c b 1 * Q else 0) := by sorry
