-- Prove2me | Theorems.hex_e3.hex_fd.Thm_PositivityTheory_KB_AffineStabilizerVanishing_dC_tk
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.dC_tk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:26:12.61663+00:00
-- url     : https://prove2.me/theorems/e3fd9d15-f0f1-5675-98bc-a052dc13b0da
-- title:
--   Affine Stabilizer Vanishing: d C tk
-- statement:
--   The Affine Stabilizer Vanishing construction uses the d C tk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L31-L43

import Definitions.hex_09.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_EvFinsetSum
import Definitions.hex_bc.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {Y : Type}

theorem PositivityTheory.KB.AffineStabilizerVanishing.dC_tk {n : ℕ} (F : (Fin (n + 1) → Y) → ℝ) (f : ℕ → Y) :
    dC F (tk (n + 2) f) = ∑ l ∈ Finset.range (n + 2), (-1 : ℝ) ^ l * F (tk (n + 1) (fc l f)) := by sorry
