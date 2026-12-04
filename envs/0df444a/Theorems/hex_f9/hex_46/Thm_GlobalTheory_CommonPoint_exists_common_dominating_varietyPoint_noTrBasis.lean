-- Prove2me | Theorems.hex_f9.hex_46.Thm_GlobalTheory_CommonPoint_exists_common_dominating_varietyPoint_noTrBasis
-- name    : GlobalTheory.CommonPoint.exists_common_dominating_varietyPoint_noTrBasis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:18:06.049482+00:00
-- url     : https://prove2.me/theorems/f946abfc-4758-53b5-bbe3-c67c3635a2a4
-- title:
--   Common Point: exists common dominating variety Point no Tr Basis
-- statement:
--   The Common Point construction uses the exists common dominating variety Point no Tr Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonDominatingVarietyPointNoTrBasis.lean#L118-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonDominatingVarietyPointNoTrBasis.lean#L118-L139

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_54.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDomainTensorComplex
import Definitions.hex_f6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueToComplexOfRationalResidueStatement
import Definitions.hex_2f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalModelAtComplexPointStatement
import Definitions.hex_0d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDominatingVarietyPointNoTrBasis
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
open GlobalTheory GlobalTheory.CommonPoint

theorem GlobalTheory.CommonPoint.exists_common_dominating_varietyPoint_noTrBasis {κ : Type} [Field κ] [Algebra ℂ κ] (c : ℕ) : ∀ (O : Fin c → Subring κ),
    (∀ i, IsLocModel (algebraMap ℂ κ) (O i) ∧ RatRes (algebraMap ℂ κ) (O i)) →
    ∃ (κ' : Type) (_ : Field κ') (_ : Algebra ℂ κ') (ρ : Fin c → (κ →ₐ[ℂ] κ')) (O' : Subring κ'),
      IsLocModel (algebraMap ℂ κ') O' ∧ RatRes (algebraMap ℂ κ') O' ∧
      ∀ i, Dominates (ρ i).toRingHom O' (O i) := by sorry
