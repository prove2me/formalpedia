-- Prove2me | Theorems.hex_e3.hex_59.Thm_GlobalTheory_SmoothNormalise_normalise_at_smooth_point
-- name    : GlobalTheory.SmoothNormalise.normalise_at_smooth_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:02:57.967146+00:00
-- url     : https://prove2.me/theorems/e3597a59-b1c2-57dd-a7eb-31b380e082ad
-- title:
--   Smooth Normalise: normalise at smooth point
-- statement:
--   The Smooth Normalise construction uses the normalise at smooth point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormaliseAtSmoothPoint.lean#L101-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormaliseAtSmoothPoint.lean#L101-L194

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_53.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceDominatingLocalDomainComplexStatement
import Definitions.hex_d8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothFiniteTypeSubalgebraInRingStatement
import Definitions.hex_8e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointLocalRingClosedPointCentreOfPlaceStatement
import Definitions.hex_40.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCoordsLocalRingOfVarietyPointResidueCStatement
import Definitions.hex_32.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormaliseAtSmoothPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_PairingOfForm_const_mem
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmoothNormalise

theorem GlobalTheory.SmoothNormalise.normalise_at_smooth_point : ∀ {κ' : Type} [Field κ'] [Algebra ℂ κ'] (O : Subring κ') (l : ℕ) (a : Fin l → κ'),
  IsLocModel (algebraMap ℂ κ') O → RatRes (algebraMap ℂ κ') O → a ≠ 0 →
  ∃ (B : Subring κ') (hB : IsLocModel (algebraMap ℂ κ') B) (r : ℕ) (τ : Fin r → B),
    RatRes (algebraMap ℂ κ') B ∧ Dominates (RingHom.id κ') B O ∧
    (letI := hB.isLocalRing; IsLocalRing.maximalIdeal B = Ideal.span (Set.range τ)) ∧
    (MvPolynomial.eval₂Hom ((algebraMap ℂ κ').codRestrict B hB.const_mem) τ).FormallyEtale ∧
    TrBasis (algebraMap ℂ κ') (fun i => (τ i : κ')) ∧ ∃ j₀, a j₀ ≠ 0 ∧ ∀ i, a i / a j₀ ∈ B := by sorry
