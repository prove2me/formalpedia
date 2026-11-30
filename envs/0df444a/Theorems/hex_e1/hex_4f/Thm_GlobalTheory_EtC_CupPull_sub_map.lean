-- Prove2me | Theorems.hex_e1.hex_4f.Thm_GlobalTheory_EtC_CupPull_sub_map
-- name    : GlobalTheory.EtC.CupPull.sub_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:13:19.167996+00:00
-- url     : https://prove2.me/theorems/e14ff1e4-67c9-5c32-808e-1ef1e8deb71b
-- title:
--   Cup Pull: sub map
-- statement:
--   The Cup Pull construction uses the sub map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupHypercohomologyPullback.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupHypercohomologyPullback.lean#L13-L17

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_4b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.CupPull

theorem GlobalTheory.EtC.CupPull.sub_map {E E' : Spc} (f : E ⟶ E') {N : ℕ} {U : Scheme.{0}} (x : Sx E N U) (j l : ℕ) (h : j + l ≤ N) :
    (x.map f).sub j l h = (x.sub j l h).map f := by sorry
