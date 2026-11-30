-- Prove2me | Theorems.hex_f1.hex_db.Thm_GlobalTheory_LeviIso_BlockGS_exists_orthonormal_triangular
-- name    : GlobalTheory.LeviIso.BlockGS.exists_orthonormal_triangular
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:19.947539+00:00
-- url     : https://prove2.me/theorems/f1db2d2a-99aa-5e0c-ae79-a634dcac1ce7
-- title:
--   Block GS: exists orthonormal triangular
-- statement:
--   The Block GS construction uses the exists orthonormal triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalTriangular.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalTriangular.lean#L17-L38

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_06.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.BlockGS

theorem GlobalTheory.LeviIso.BlockGS.exists_orthonormal_triangular {ι V : Type} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (f : ι → V) (hf : LinearIndependent ℂ f) :
    ∃ (g : ι → V) (P Q : ι → ι → ℂ), Orthonormal ℂ g ∧ (∀ y x, x < y → P y x = 0 ∧ Q y x = 0) ∧
      (∀ x, f x = ∑ y, P y x • g y) ∧ ∀ x, g x = ∑ y, Q y x • f y := by sorry
