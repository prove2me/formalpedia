-- Prove2me | Theorems.hex_f5.hex_a5.Thm_GlobalTheory_LatDRCrd_isDominant_spMap_of_injective
-- name    : GlobalTheory.LatDRCrd.isDominant_spMap_of_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:47:19.042763+00:00
-- url     : https://prove2.me/theorems/f5a5eff8-7371-5438-be0f-12941a2e2192
-- title:
--   Lat DRCrd: is Dominant sp Map of injective
-- statement:
--   The Lat DRCrd construction uses the is Dominant sp Map of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDominantSpMapOfInjective.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDominantSpMapOfInjective.lean#L11-L14

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDominantSpMapOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.LatDRCrd

theorem GlobalTheory.LatDRCrd.isDominant_spMap_of_injective {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (h : Function.Injective φ) : IsDominant (spMap φ) := by sorry
