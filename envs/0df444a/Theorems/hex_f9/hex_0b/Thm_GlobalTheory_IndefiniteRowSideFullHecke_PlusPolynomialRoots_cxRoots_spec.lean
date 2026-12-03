-- Prove2me | Theorems.hex_f9.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlusPolynomialRoots_cxRoots_spec
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots.cxRoots_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:02:55.395613+00:00
-- url     : https://prove2.me/theorems/f90b1d91-0f70-52d9-b958-fe09de7a3355
-- title:
--   Plus Polynomial Roots: cx Roots spec
-- statement:
--   The Plus Polynomial Roots construction uses the cx Roots spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/EllipticPartTestData.lean#L198-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/EllipticPartTestData.lean#L198-L199

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d2.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_EllipticPartTestData
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
variable {r : ℕ}
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots.cxRoots_spec (τ : E →+* ℂ) (P : PPol σ r) : P.1.map τ = ∏ i, (X - C (cxRoots τ P i)) := by sorry
