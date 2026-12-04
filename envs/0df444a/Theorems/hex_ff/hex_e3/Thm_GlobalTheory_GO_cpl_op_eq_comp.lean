-- Prove2me | Theorems.hex_ff.hex_e3.Thm_GlobalTheory_GO_cpl_op_eq_comp
-- name    : GlobalTheory.GO.cpl_op_eq_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:56:47.886706+00:00
-- url     : https://prove2.me/theorems/ffe37049-8ac0-5691-b434-26c4c219963d
-- title:
--   GO: cpl op eq comp
-- statement:
--   The GO construction uses the cpl op eq comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumFibreEqSumOrbits.lean#L152-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumFibreEqSumOrbits.lean#L152-L166

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S₀ S S₁ : GSD K} {Y : Cpl S}

theorem GlobalTheory.GO.cpl_op_eq_comp {K : Type} [Field K] [NumberField K] [StarRing K] {S₀ S S₁ : GSD K} {Y : Cpl S}
    (A : CplKer S₀ S S₁ Y) (h₀ : S₀.Ok) (h : S.Ok) :
    ∃ (h' : (cplGSD S Y).Ok) (k1 : ClsKer S₀ (cplGSD S Y)) (k2 : ClsKer (cplGSD S Y) S₁),
      (∀ d₀ (d : Y.Pts), k1.k d₀ d = A.k1 d₀ d.1.1 d.1.2) ∧ (∀ (d : Y.Pts) d₁, k2.k d d₁ = A.k2 d.1.1 d.1.2 d₁) ∧
        (A.comp h S.outSec).op h₀ = (k2.op h').comp (k1.op h₀) := by sorry
