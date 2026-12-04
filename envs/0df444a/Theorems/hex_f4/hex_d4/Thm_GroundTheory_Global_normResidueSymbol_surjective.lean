-- Prove2me | Theorems.hex_f4.hex_d4.Thm_GroundTheory_Global_normResidueSymbol_surjective
-- name    : GroundTheory.Global.normResidueSymbol_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:12.083967+00:00
-- url     : https://prove2.me/theorems/f4d4917a-bb8d-51b6-8c6d-2df013d396fe
-- title:
--   Global: norm Residue Symbol surjective
-- statement:
--   The Global construction uses the norm Residue Symbol surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/LocalSurjective.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/LocalSurjective.lean#L17-L23

import Mathlib
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField SemiLocal AdeleBaseChange IdeleGroup
open scoped Pointwise
noncomputable section
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [CharZero k] {M : Type*} [Field M] [Algebra k M] [FiniteDimensional k M] [IsGalois k M]
  [IsMulCommutative (M ≃ₐ[k] M)]

theorem GroundTheory.Global.normResidueSymbol_surjective : Function.Surjective (normResidueSymbol k M) := by sorry
