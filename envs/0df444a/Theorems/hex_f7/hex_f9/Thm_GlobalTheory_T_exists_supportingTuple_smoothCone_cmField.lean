-- Prove2me | Theorems.hex_f7.hex_f9.Thm_GlobalTheory_T_exists_supportingTuple_smoothCone_cmField
-- name    : GlobalTheory.T.exists_supportingTuple_smoothCone_cmField
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T05:37:10.380995+00:00
-- url     : https://prove2.me/theorems/f7f94735-a495-5984-8ed8-f3d2a0d2939f
-- title:
--   T: exists supporting Tuple smooth Cone cm Field
-- statement:
--   The T construction uses the exists supporting Tuple smooth Cone cm Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportingTupleSmoothConeCmFieldStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportingTupleSmoothConeCmFieldStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ff.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportingTupleSmoothConeCmField
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_b5.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportingTupleSmoothConeCmFieldStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_supportingTuple_smoothCone_cmField : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (φ : InvFun (NumberField.RingOfIntegers E)) (X : Type) [AddCommGroup X] [Module (NumberField.RingOfIntegers E) X] [Module.Finite (NumberField.RingOfIntegers E) X] [Module.Projective (NumberField.RingOfIntegers E) X], IsPolFanOn H.bar φ X → ∀ (r : ℕ) (γ : Fin r → LinearMap.BilinForm ℤ X), IsCone H.bar φ γ → ∃ (d m : ℕ) (a : Fin m → X), 1 ≤ d ∧ Supports H.bar φ d γ a := by sorry
