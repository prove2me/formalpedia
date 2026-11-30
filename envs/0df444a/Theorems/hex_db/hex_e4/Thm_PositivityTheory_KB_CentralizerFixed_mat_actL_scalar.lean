-- Prove2me | Theorems.hex_db.hex_e4.Thm_PositivityTheory_KB_CentralizerFixed_mat_actL_scalar
-- name    : PositivityTheory.KB.CentralizerFixed.mat_actL_scalar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:51.66085+00:00
-- url     : https://prove2.me/theorems/dbe4721c-5e71-54c2-b348-80c0d27fa25b
-- title:
--   Centralizer Fixed: mat act L scalar
-- statement:
--   The Centralizer Fixed construction uses the mat act L scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ActLEqOfScalar.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ActLEqOfScalar.lean#L27-L35

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_fc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
import Definitions.hex_49.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ActLEqOfScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.CentralizerFixed.mat_actL_scalar (g : Gp L N) (c : InfinitePlace L → ℂ) (hc : ∀ w, c w ≠ 0)
    (hg : ∀ w, ((g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = Matrix.scalar (Fin N) (c w))
    (h : HS L N) (w : InfinitePlace L) :
    mat (actL g h) w = (((‖c w‖ ^ 2)⁻¹ : ℝ) : ℂ) • mat h w := by sorry
