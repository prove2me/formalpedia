-- Prove2me | Theorems.hex_ef.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_isRegularLocalRing_of_isLocalization_etale
-- name    : FunctorialResolution.EmbeddedResolution.isRegularLocalRing_of_isLocalization_etale
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:14:54.354798+00:00
-- url     : https://prove2.me/theorems/ef9eae9e-7b35-47ef-af56-c7ec71f90d8b
-- title:
--   Embedded Resolution: is Regular Local Ring of is Localization etale
-- statement:
--   The Embedded Resolution construction uses the is Regular Local Ring of is Localization etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/EtaleCoordinates/CoordinatePolynomialRing.lean#L100-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/EtaleCoordinates/CoordinatePolynomialRing.lean#L100-L106

import Mathlib
import Definitions.hex_6d.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothRegular
import Definitions.hex_ac.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinatePolynomialRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem FunctorialResolution.EmbeddedResolution.isRegularLocalRing_of_isLocalization_etale (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (CoordPolynomialRing k m) S] [Algebra.Etale (CoordPolynomialRing k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] :
    IsRegularLocalRing A := by sorry
