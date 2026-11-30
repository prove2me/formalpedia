-- Prove2me | Theorems.hex_ee.hex_ca.Thm_PositivityTheory_EqVol_coordR_add
-- name    : PositivityTheory.EqVol.coordR_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:17:31.51208+00:00
-- url     : https://prove2.me/theorems/eeca2589-3515-58d5-b38b-108de1d99dc6
-- title:
--   Eq Vol: coord R add
-- statement:
--   The Eq Vol construction uses the coord R add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/ExistsDualBasis.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/ExistsDualBasis.lean#L93-L94

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
variable (l : (Fin N → E) →ₗ[F] F) (R : Type) [CommRing R] [Algebra F R]
variable {R}

theorem PositivityTheory.EqVol.coordR_add (x y : Fin N → R ⊗[F] E) : coordR l R (x + y) = coordR l R x + coordR l R y := by sorry
