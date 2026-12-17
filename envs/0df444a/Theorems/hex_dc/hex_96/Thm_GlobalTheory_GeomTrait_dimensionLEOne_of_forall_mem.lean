-- Prove2me | Theorems.hex_dc.hex_96.Thm_GlobalTheory_GeomTrait_dimensionLEOne_of_forall_mem
-- name    : GlobalTheory.GeomTrait.dimensionLEOne_of_forall_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:28:21.832035+00:00
-- url     : https://prove2.me/theorems/dc9616ca-c597-529a-b21a-7028e32229e5
-- title:
--   Geom Trait: dimension LEOne of forall mem
-- statement:
--   The Geom Trait construction uses the dimension LEOne of forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrLiftOfGeometricPoint.lean#L17-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrLiftOfGeometricPoint.lean#L17-L54

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiabelianExtensionDvr
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrLiftOfGeometricPoint
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeomTrait
open IsLocalRing

theorem GlobalTheory.GeomTrait.dimensionLEOne_of_forall_mem {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    {f : R} (hf : f ≠ 0) (h : ∀ q : Ideal R, q.IsPrime → q ≠ ⊥ → f ∈ q) : Ring.DimensionLEOne R := by sorry
