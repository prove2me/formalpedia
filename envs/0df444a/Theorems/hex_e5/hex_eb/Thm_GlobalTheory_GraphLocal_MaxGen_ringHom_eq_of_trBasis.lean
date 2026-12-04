-- Prove2me | Theorems.hex_e5.hex_eb.Thm_GlobalTheory_GraphLocal_MaxGen_ringHom_eq_of_trBasis
-- name    : GlobalTheory.GraphLocal.MaxGen.ringHom_eq_of_trBasis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:46:36.484477+00:00
-- url     : https://prove2.me/theorems/e5ebc3a8-b71c-5ce7-acab-5d6d1fe910ed
-- title:
--   Max Gen: ring Hom eq of tr Basis
-- statement:
--   The Max Gen construction uses the ring Hom eq of tr Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GraphIdealLocalizationMaximalIdealEqSpan.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GraphIdealLocalizationMaximalIdealEqSpan.lean#L19-L42

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphIdealLocalizationMaximalIdealEqSpan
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair GlobalTheory.GraphLocal
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GraphLocal GlobalTheory.GraphLocal.MaxGen

theorem GlobalTheory.GraphLocal.MaxGen.ringHom_eq_of_trBasis {F κ D ι : Type} [Field F] [Field κ] [CharZero κ] [Algebra F κ]
    [CommRing D] [IsLocalRing D] {z : ι → κ} (hz : IsTranscendenceBasis F z) (α β : κ →+* D)
    (hc : ∀ a, α (algebraMap F κ a) = β (algebraMap F κ a)) (hzz : ∀ i, α (z i) = β (z i))
    (hm : ∀ x, ¬ IsUnit (α x - β x)) : α = β := by sorry
