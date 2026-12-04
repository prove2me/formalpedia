-- Prove2me | Theorems.hex_f6.hex_53.Thm_GlobalTheory_PartsCompare_heckePolyOf_dual
-- name    : GlobalTheory.PartsCompare.heckePolyOf_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:32:08.258618+00:00
-- url     : https://prove2.me/theorems/f6534b40-e00e-5daf-95f4-04132c40db66
-- title:
--   Parts Compare: hecke Poly Of dual
-- statement:
--   The Parts Compare construction uses the hecke Poly Of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitDetOfSplitDetermines.lean#L69-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitDetOfSplitDetermines.lean#L69-L95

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

theorem GlobalTheory.PartsCompare.heckePolyOf_dual {n q : ℕ} (hq : (q : K) ≠ 0) {a b : ℕ → K} (h0 : a 0 = 1)
    (h : ∀ k ≤ n, a n * b k = a (n - k)) :
    Formalism.L2.Col.heckePolyOf n q b = dualPoly ((q : K) ^ (n - 1)) (Formalism.L2.Col.heckePolyOf n q a) := by sorry
