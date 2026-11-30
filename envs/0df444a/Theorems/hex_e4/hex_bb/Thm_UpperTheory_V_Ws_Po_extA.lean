-- Prove2me | Theorems.hex_e4.hex_bb.Thm_UpperTheory_V_Ws_Po_extA
-- name    : UpperTheory.V.Ws.Po.extA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:29:24.484028+00:00
-- url     : https://prove2.me/theorems/e4bb7494-150b-5c54-9b10-f0b84d905d35
-- title:
--   Po: ext A
-- statement:
--   The Po construction uses the ext A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PolynomialTori/ExtGraded.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PolynomialTori/ExtGraded.lean#L50-L55

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_26.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MapRepApply
import Definitions.hex_81.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GrNoeth
import Definitions.hex_17.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_ExtGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.Ws.Po.extA :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (W : WPres O X R), (∀ s, W.z s ∈ maximalIdeal R) → ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra O K] (y : W.gr 0 →ₐ[O] K),
      ∃ ξ : W.A →ₐ[O] K, ∀ b : W.gr 0, ξ b = y b := by sorry
