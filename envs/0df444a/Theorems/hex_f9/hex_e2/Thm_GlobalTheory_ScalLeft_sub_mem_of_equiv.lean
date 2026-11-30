-- Prove2me | Theorems.hex_f9.hex_e2.Thm_GlobalTheory_ScalLeft_sub_mem_of_equiv
-- name    : GlobalTheory.ScalLeft.sub_mem_of_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:45:43.13443+00:00
-- url     : https://prove2.me/theorems/f9e297ac-7e20-5ec8-beae-07385d9d88f9
-- title:
--   Scal Left: sub mem of equiv
-- statement:
--   The Scal Left construction uses the sub mem of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L11-L25

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ScalLeft

theorem GlobalTheory.ScalLeft.sub_mem_of_equiv {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} (S T : Subrepresentation ρ) {σ : Representation ℂ G W}
    (φ : (subQuot S T).Equiv σ) (z : G) (c : ℂ) (hz : ∀ x, σ z x = c • x) (v : V)
    (hv : v ∈ S.toSubmodule) : ρ z v - c • v ∈ T.toSubmodule := by sorry
