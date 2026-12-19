-- Prove2me | Theorems.hex_f6.hex_2b.Thm_GlobalTheory_IwFn_hLin_apply
-- name    : GlobalTheory.IwFn.hLin_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:49:58.782813+00:00
-- url     : https://prove2.me/theorems/f62b144b-9ac4-5697-80c3-40cc2b8a2562
-- title:
--   Iw Fn: h Lin apply
-- statement:
--   The Iw Fn construction uses the h Lin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IwahoriAdmissibleSet.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IwahoriAdmissibleSet.lean#L25-L26

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_e9.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolCuspLevDeltaNeBot
import Definitions.hex_76.hex_17.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IwahoriAdmissibleSet
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.TfJl ValuativeRel Matrix
open GlobalTheory GlobalTheory.IwFn
variable {G : Type} [Group G] {U : Subgroup G}

theorem GlobalTheory.IwFn.hLin_apply {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → HeckeFn U) (g : G) :
    (hLin s c f).toFun g = ∑ i ∈ s, c i * (f i).toFun g := by sorry
