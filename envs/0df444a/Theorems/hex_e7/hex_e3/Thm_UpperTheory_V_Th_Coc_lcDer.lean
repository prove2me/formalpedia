-- Prove2me | Theorems.hex_e7.hex_e3.Thm_UpperTheory_V_Th_Coc_lcDer
-- name    : UpperTheory.V.Th.Coc.lcDer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:09:26.875063+00:00
-- url     : https://prove2.me/theorems/e7e30ea8-951b-51a6-b4c0-078330cdb37f
-- title:
--   Coc: lc Der
-- statement:
--   The Coc construction uses the lc Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/DualModuleCocycles/DerPow.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/DualModuleCocycles/DerPow.lean#L41-L54

import Definitions.hex_85.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_DualModuleCocycles_RepRSingle
import Definitions.hex_83.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_DualModuleCocycles_DerPow
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.Pa UpperTheory.V.Th UpperTheory.V.Th.Coc

theorem UpperTheory.V.Th.Coc.lcDer :
    ∀ {O R Γ : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R] [TopologicalSpace Γ] (m : ℕ), (∀ f : Γ → O, AdicCont (maximalIdeal O) f → IsLocallyConstant fun g => Ideal.Quotient.mk (maximalIdeal O ^ m) (f g)) ∧ ∀ (x : R →ₐ[O] O) (δ : R →ₗ[O] Om O m), IsDer x δ → ∀ f : Γ → R, AdicCont (maximalIdeal R) f → IsLocallyConstant fun g => δ (f g) := by sorry
