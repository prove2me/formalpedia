-- Prove2me | Theorems.hex_f4.hex_f4.Thm_GlobalTheory_HodgeTateGlobal_rkOf_eq
-- name    : GlobalTheory.HodgeTateGlobal.rkOf_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:38.043654+00:00
-- url     : https://prove2.me/theorems/f4f42c97-9825-59b5-b2d6-5861c87d72c5
-- title:
--   Hodge Tate Global: rk Of eq
-- statement:
--   The Hodge Tate Global construction uses the rk Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L208-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L208-L211

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal
variable {D : D7}
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.HodgeTateGlobal.rkOf_eq (jc : KW p →+* ℂ) (τ : Emb D p) (τ₀ : D.what₂.Tau) (h : jc.comp τ = tauEmb D τ₀) (N j : ℕ) :
    rkOf (PsiOf D jc) N j τ = j := by sorry
