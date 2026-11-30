-- Prove2me | Theorems.hex_fd.hex_3a.Thm_GlobalTheory_Mean4_wallPt_norm_le
-- name    : GlobalTheory.Mean4.wallPt_norm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:49:54.710413+00:00
-- url     : https://prove2.me/theorems/fd3a8af9-9ae5-4ef4-891c-d8f97453caeb
-- title:
--   Mean4: wall Pt norm le
-- statement:
--   The Mean4 construction uses the wall Pt norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallBoundOfPolySize.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallBoundOfPolySize.lean#L18-L22

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_76.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBoundStatement
import Definitions.hex_b2.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsDenseInWallStatement
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallBoundOfPolySize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4
variable {D : D7} {Y : ShimX D.what₂.Tau}

theorem GlobalTheory.Mean4.wallPt_norm_le (u : Wt Y) (hu : ∀ τ i, |u τ i| ≤ 1 / 2) : ‖wallPt u 0‖ ≤ 1 / 2 := by sorry
