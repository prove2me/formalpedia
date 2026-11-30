-- Prove2me | Theorems.hex_e2.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_prod_dual_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.prod_dual_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:29:48.428785+00:00
-- url     : https://prove2.me/theorems/e2a3a2f3-0271-46e3-b559-b39e2095ca49
-- title:
--   Hodge Inh: prod dual eq
-- statement:
--   The Hodge Inh construction uses the prod dual eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L537-L552
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L537-L552

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_15.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Lat_IsVBOn_dual
import Theorems.hex_05.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
variable {Ω : Type} [Field Ω] {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.prod_dual_eq {L : Lat ξ Ω} {q : Cpt ξ} {t δ : Ω} (ht : t ≠ 0) (hδ : δ⁻¹ ∈ regAt ξ q)
    (h : L q = Submodule.span (regAt ξ q) {t}) : L.prod L.dual q = latH (regAt ξ q) δ t := by sorry
