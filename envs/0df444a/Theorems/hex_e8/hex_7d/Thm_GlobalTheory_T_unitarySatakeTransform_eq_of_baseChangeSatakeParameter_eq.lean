-- Prove2me | Theorems.hex_e8.hex_7d.Thm_GlobalTheory_T_unitarySatakeTransform_eq_of_baseChangeSatakeParameter_eq
-- name    : GlobalTheory.T.unitarySatakeTransform_eq_of_baseChangeSatakeParameter_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:52:32.42539+00:00
-- url     : https://prove2.me/theorems/e87dc8aa-a1e4-5168-a130-a2fc60d7d4af
-- title:
--   T: unitary Satake Transform eq of base Change Satake Parameter eq
-- statement:
--   The T construction uses the unitary Satake Transform eq of base Change Satake Parameter eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitarySatakeTransformEqOfBaseChangeSatakeParameStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitarySatakeTransformEqOfBaseChangeSatakeParameStatement.lean#L6-L7

import Mathlib
import Definitions.hex_91.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitarySatakeTransformEqOfBaseChangeSatakeParame
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_37.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitarySatakeTransformEqOfBaseChangeSatakeParameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitarySatakeTransform_eq_of_baseChangeSatakeParameter_eq : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q n : ℕ), IsUnramInv ϖ σ q → ∀ α α' : Fin (n / 2) → ℂˣ, GlobalTheory.LGrp.bcParam n α = GlobalTheory.LGrp.bcParam n α' → ∀ φ ∈ Hecke ℂ (KU σ n), SatU ϖ q φ (fun i => (α i : ℂ)) = SatU ϖ q φ (fun i => (α' i : ℂ)) := by sorry
