-- Prove2me | Theorems.hex_e8.hex_b1.Thm_UpperTheory_type_dual_twist_iff
-- name    : UpperTheory.type_dual_twist_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:04:15.556194+00:00
-- url     : https://prove2.me/theorems/e8b16f36-9929-56bc-a81c-b9d222ce0e3e
-- title:
--   Upper Theory: type dual twist iff
-- statement:
--   The Upper Theory construction uses the type dual twist iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/KisinPhiModules/TypeDualTwistIff.lean#L66-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/KisinPhiModules/TypeDualTwistIff.lean#L66-L117

import Definitions.hex_a8.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_TypeSt
import Definitions.hex_ae.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycFacts
import Definitions.hex_e5.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_KisinPhiModules_TypeDualTwistIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.Loc UpperTheory.V.Lit
open TensorProduct GlobalTheory.Pst Polynomial Matrix

theorem UpperTheory.type_dual_twist_iff :
    ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] B] (n : ℕ) (ρ : ↥(GK K) →* GL (Fin n) B) (a : ℤ) (t : ↥(GK K) → B), TypeSt K (colRep ρ) n t ↔ TypeLit K (colRep (dualTw (((cycA l l B).comp (GK K).subtype) ^ (-a)) ρ)) n t := by sorry
