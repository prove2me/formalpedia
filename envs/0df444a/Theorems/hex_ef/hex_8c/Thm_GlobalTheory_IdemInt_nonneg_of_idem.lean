-- Prove2me | Theorems.hex_ef.hex_8c.Thm_GlobalTheory_IdemInt_nonneg_of_idem
-- name    : GlobalTheory.IdemInt.nonneg_of_idem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:23:58.754737+00:00
-- url     : https://prove2.me/theorems/ef8c940b-294e-5041-ac83-c7c540ebfc97
-- title:
--   Idem Int: nonneg of idem
-- statement:
--   The Idem Int construction uses the nonneg of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralCombIdempotentSectionsNonnegOverPlace.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralCombIdempotentSectionsNonnegOverPlace.lean#L18-L27

import Mathlib
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_90.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralCombIdempotentSectionsNonnegOverPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IdemInt
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot39
variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra K R]
  {la : HeightOneSpectrum (𝓞 K)} {u : R → EReal}

theorem GlobalTheory.IdemInt.nonneg_of_idem (hu : IsVal la u) {x : R} (hx : x * x = x) : 0 ≤ u x := by sorry
