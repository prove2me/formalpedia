-- Prove2me | Theorems.hex_f4.hex_bf.Thm_GlobalTheory_NoInvPairing_admissible_discreteSeries_harishChandraModule
-- name    : GlobalTheory.NoInvPairing.admissible_discreteSeries_harishChandraModule
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:25.724134+00:00
-- url     : https://prove2.me/theorems/f4bf0c17-e9d0-512b-a718-e5ae94141cde
-- title:
--   No Inv Pairing: admissible discrete Series harish Chandra Module
-- statement:
--   The No Inv Pairing construction uses the admissible discrete Series harish Chandra Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoInvariantPairingSmallerFockSource.lean#L225-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoInvariantPairingSmallerFockSource.lean#L225-L228

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_61.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NoInvPairing
variable {p q r s : ℕ} {T₂ : GrpData r s}
variable (R : DSRep T₂)

theorem GlobalTheory.NoInvPairing.admissible_discreteSeries_harishChandraModule (X : ProvA) (hUnit : admQ5 X) (r s : ℕ) (h : 1 ≤ r + s) (lam' : Ix r s → ℚ) :
    AdmGK (X.ds r s lam').HK := by sorry
