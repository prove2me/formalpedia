-- Prove2me | Theorems.hex_e2.hex_25.Thm_LateralTheory_E_LeafSurj0WPf_secKill
-- name    : LateralTheory.E.LeafSurj0WPf.secKill
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:30:06.839785+00:00
-- url     : https://prove2.me/theorems/e2255651-b426-54f5-8770-4417f8b18620
-- title:
--   Leaf Surj0 WPf: sec Kill
-- statement:
--   The Leaf Surj0 WPf construction uses the sec Kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResZeroOfRange.lean#L49-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResZeroOfRange.lean#L49-L66

import Definitions.hex_9f.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_CovOfPoints
import Definitions.hex_b1.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_LeafNegPf
import Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_PointDetect0Of
import Definitions.hex_a8.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeExactPf
import Definitions.hex_d2.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPtPf
import Definitions.hex_3b.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafOfRingsLocSurjPf
import Definitions.hex_e4.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_LeafOfRingsLocInjPf
import Definitions.hex_2d.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwAdjPf
import Definitions.hex_e3.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwGenPf
import Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
import Definitions.hex_97.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_ResZeroOfRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafSurj0WPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.E8.TwSec

theorem LateralTheory.E.LeafSurj0WPf.secKill (q : ℕ) [NeZero q] {X Z : Scheme.{0}} (ι : Z ⟶ X) (j : ℤ) (s : Sec (tw q j) X) (hs : Sec.res ι s = 0)
    (z : Z) : ∃ (W : Scheme.{0}) (w : W ⟶ X), Etale w ∧ ι z ∈ Set.range w ∧ Sec.res w s = 0 := by sorry
