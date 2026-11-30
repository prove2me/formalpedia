-- Prove2me | Theorems.hex_dd.hex_9d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_exists_unit__560add59ebbf
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_exists_unit__560add59ebbf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:55:02.902957+00:00
-- url     : https://prove2.me/theorems/dd9daae5-ff3a-5d1e-9e3e-bbe933f75794
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Fr Gauge Lamex exists unit  560add59ebbf: P2 M Global Theory Companion Theory Ar Flat Fr Gauge Lamex exists unit  560add59ebbf
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Fr Gauge Lamex exists unit  560add59ebbf construction uses the P2 M Global Theory Companion Theory Ar Flat Fr Gauge Lamex exists unit  560add59ebbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeTransform.lean#L255-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeTransform.lean#L255-L259

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_41.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeneratorRatioUnitExistsStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Definitions.hex_e9.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeTransform
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermB Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
variable {Xs Ys F : Scheme.{0}} {L : LB Xs} {M : LB Ys} {f : F ⟶ Xs} {g : F ⟶ Ys}
  (w : LB.Iso (L.pull f) (M.pull g)) {K : Type} [Fintype K] {Y₀ Y₁ : Scheme.{0}} {ε : K → ℤ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_exists_unit__560add59ebbf (A : Type) [CommRing A] (u : Γ(Sp A, ⊤)ˣ) : ∃ U : Aˣ, unitΓ U⁻¹ = u := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«FrGauge».«Lamex».«exists_unitΓ» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_exists_unit__560add59ebbf
