-- Prove2me | Theorems.hex_dd.hex_d0.Thm_CrystallineSemistableComparison_GeoA_isOpen_stabilizer
-- name    : CrystallineSemistableComparison.GeoA.isOpen_stabilizer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T02:27:20.199333+00:00
-- url     : https://prove2.me/theorems/ddd0dc41-3190-565c-8b21-d4ff78dd3a8e
-- title:
--   Geo A: is Open stabilizer
-- statement:
--   The Geo A construction uses the is Open stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/IsOpenStabilizer.lean#L90-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/IsOpenStabilizer.lean#L90-L108

import Mathlib
import Definitions.hex_4c.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_IsOpenStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.GeoA
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : Type) [CommRing R] [Algebra k R]
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable [IsGalois k Ω]
omit [IsGalois k Ω]

theorem CrystallineSemistableComparison.GeoA.isOpen_stabilizer [Algebra.IsIntegral k Ω] (x : Ω ⊗[k] R) :
    IsOpen (MulAction.stabilizer (Ω ≃ₐ[k] Ω) x : Set (Ω ≃ₐ[k] Ω)) := by sorry
