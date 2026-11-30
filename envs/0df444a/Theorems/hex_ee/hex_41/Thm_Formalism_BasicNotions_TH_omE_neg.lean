-- Prove2me | Theorems.hex_ee.hex_41.Thm_Formalism_BasicNotions_TH_omE_neg
-- name    : Formalism.BasicNotions.TH.omE_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:43:28.366515+00:00
-- url     : https://prove2.me/theorems/ee416b0e-fe13-5479-a923-2577eb9723dd
-- title:
--   TH: om E neg
-- statement:
--   The TH construction uses the om E neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L268-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L268-L273

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.TH
open Matrix MeasureTheory
attribute [instance] GKMod.acg GKMod.mod
attribute [instance] GrpData.grp GrpData.top GrpData.tgrp GrpData.ms GrpData.bs GrpData.isHaar
attribute [instance] URep.nacg URep.ips URep.cs
open MvPolynomial

theorem Formalism.BasicNotions.TH.omE_neg {p q r s : ℕ} (l : Ln p q r s) (hl : linePos l = false) (α : Ln p q r s →₀ ℕ) :
    omE l l (monomial α 1) = (-(((α l : ℕ) : ℂ) + 1 / 2)) • monomial α 1 := by sorry
