-- Prove2me | Theorems.hex_ec.hex_f0.Thm_GlobalTheory_PartsCompare_dualPoly_comp
-- name    : GlobalTheory.PartsCompare.dualPoly_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:09:40.806143+00:00
-- url     : https://prove2.me/theorems/ecf0cccd-59a9-5619-bb09-8910a5386043
-- title:
--   Parts Compare: dual Poly comp
-- statement:
--   The Parts Compare construction uses the dual Poly comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitDetOfSplitDetermines.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitDetOfSplitDetermines.lean#L25-L42

import Mathlib
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_33.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisedDualSystem
import Definitions.hex_94.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BaseSetLabels
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev IsDedekindDomain NumberField Polynomial
open scoped Pointwise
open GlobalTheory GlobalTheory.PartsCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {K L : Type} [Field K] [Field L]

theorem GlobalTheory.PartsCompare.dualPoly_comp {a : K} (ha : a ≠ 0) (s : K) (p : K[X]) :
    dualPoly s (p.comp (C a⁻¹ * X)) = dualPoly (s * a) p := by sorry
