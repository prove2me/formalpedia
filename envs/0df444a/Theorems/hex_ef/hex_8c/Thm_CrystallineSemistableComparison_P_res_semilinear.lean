-- Prove2me | Theorems.hex_ef.hex_8c.Thm_CrystallineSemistableComparison_P_res_semilinear
-- name    : CrystallineSemistableComparison.P.res_semilinear
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:19.724222+00:00
-- url     : https://prove2.me/theorems/ef8c8083-778b-5ab1-aca7-3b5894c71674
-- title:
--   P: res semilinear
-- statement:
--   The P construction uses the res semilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L528-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L528-L563

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison.CechClassBoundaries

theorem CrystallineSemistableComparison.P.res_semilinear : ∀ {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {K : Cx.{w} R} {L : Cx.{w'} R'} (φ : Cx.Hom K L σ) {M : Type w''} [AddCommGroup M] [Module R M] {M' : Type t} [AddCommGroup M'] [Module R' M'] (ε : M →ₗ[R] K.X 0) (ε' : M' →ₗ[R'] L.X 0) (a : M →ₛₗ[σ] M') (s : R), Function.Bijective a → (∀ n, Function.Bijective (φ.f n)) → (∀ x, φ.f 0 (ε x) = ε' (a x)) → (K.ResUpTo s ε ↔ L.ResUpTo (σ s) ε') := by sorry
