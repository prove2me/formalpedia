-- Prove2me | Theorems.hex_ed.hex_bb.Thm_GlobalTheory_Mem_AnisoQuotient_norm_hform_le
-- name    : GlobalTheory.Mem.AnisoQuotient.norm_hform_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:12:58.286481+00:00
-- url     : https://prove2.me/theorems/edbb5568-f959-5aee-89b1-3d9d067ba468
-- title:
--   Aniso Quotient: norm hform le
-- statement:
--   The Aniso Quotient construction uses the norm hform le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L133-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L133-L143

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient
variable {E I : Type} [Field E] [NumberField E] [Fintype I] {τ : I → (E →+* ℂ)}
omit [NumberField E]

theorem GlobalTheory.Mem.AnisoQuotient.norm_hform_le {n : ℕ} (J : Matrix (Fin n) (Fin n) (I → ℂ)) {x y : Fin n → I → ℂ} {R : ℝ}
    (hx : ∀ a, ‖x a‖ ≤ R) (hy : ∀ a, ‖y a‖ ≤ R) (hR : 0 ≤ R) :
    ‖Formalism.UG.hform (starRingEnd (I → ℂ)) J x y‖ ≤ (∑ a, ∑ b, ‖J a b‖) * R ^ 2 := by sorry
