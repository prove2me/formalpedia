-- Prove2me | Theorems.hex_f8.hex_a7.Thm_GroundTheory_Global_normResidueSymbol_apply
-- name    : GroundTheory.Global.normResidueSymbol_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:49.382635+00:00
-- url     : https://prove2.me/theorems/f8a78486-23b9-517d-8c35-25c31188f4de
-- title:
--   Global: norm Residue Symbol apply
-- statement:
--   The Global construction uses the norm Residue Symbol apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RangeFiniteLocalNormLeKerLocalSymbol.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RangeFiniteLocalNormLeKerLocalSymbol.lean#L75-L79

import Mathlib
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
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
open IsDedekindDomain NumberField SemiLocal
open scoped Pointwise
noncomputable section
variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [CharZero k] (M : Type*) [Field M] [Algebra k M] [FiniteDimensional k M]
variable [IsGalois k M] [IsMulCommutative (M ≃ₐ[k] M)]
variable {k M}

theorem GroundTheory.Global.normResidueSymbol_apply (x : kˣ) (y : M) :
    normResidueSymbol k M x y = (residueImageEquiv k M).symm
      (LocalField.abelianRestrict (residueImage k M)
        (LocalField.localReciprocityLimit k (AlgebraicClosure k) x) (residueImageEquiv k M y)) := by sorry
