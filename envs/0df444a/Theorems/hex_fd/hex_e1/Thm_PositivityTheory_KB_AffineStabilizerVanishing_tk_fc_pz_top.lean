-- Prove2me | Theorems.hex_fd.hex_e1.Thm_PositivityTheory_KB_AffineStabilizerVanishing_tk_fc_pz_top
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.tk_fc_pz_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:27:21.244155+00:00
-- url     : https://prove2.me/theorems/fde107e3-af62-541d-acf7-9a07c348e8da
-- title:
--   Affine Stabilizer Vanishing: tk fc pz top
-- statement:
--   The Affine Stabilizer Vanishing construction uses the tk fc pz top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L67-L71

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
variable (v : Y → Y) (f : ℕ → Y)

theorem PositivityTheory.KB.AffineStabilizerVanishing.tk_fc_pz_top (m : ℕ) : tk (m + 2) (fc (m + 2) (pz v (m + 2) f)) = tk (m + 2) f := by sorry
