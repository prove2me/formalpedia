-- Prove2me | Theorems.hex_ee.hex_01.Thm_P2M_PositivityTheory_KB_WhittakerCocycle_isClosed_simp__fd7fa85d3b54
-- name    : P2M_PositivityTheory_KB_WhittakerCocycle_isClosed_simp__fd7fa85d3b54
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:53:31.176228+00:00
-- url     : https://prove2.me/theorems/ee019795-678d-4113-8b3c-92ed6bfde814
-- title:
--   P2 M Positivity Theory KB Whittaker Cocycle is Closed simp  fd7fa85d3b54: P2 M Positivity Theory KB Whittaker Cocycle is Closed simp  fd7fa85d3b54
-- statement:
--   The P2 M Positivity Theory KB Whittaker Cocycle is Closed simp  fd7fa85d3b54 construction uses the P2 M Positivity Theory KB Whittaker Cocycle is Closed simp  fd7fa85d3b54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/IntegrableOnSimp.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/IntegrableOnSimp.lean#L13-L18

import Definitions.hex_dd.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_SimplexMem
import Definitions.hex_1b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_IntegrableOnSimp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem P2M_PositivityTheory_KB_WhittakerCocycle_isClosed_simp__fd7fa85d3b54 (q : ℕ) : IsClosed (simp' q) := by sorry

alias «PositivityTheory».«KB».«WhittakerCocycle».«isClosed_simp'» := P2M_PositivityTheory_KB_WhittakerCocycle_isClosed_simp__fd7fa85d3b54
