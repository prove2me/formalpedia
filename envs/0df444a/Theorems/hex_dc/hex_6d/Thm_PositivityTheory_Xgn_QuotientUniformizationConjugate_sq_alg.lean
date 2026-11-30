-- Prove2me | Theorems.hex_dc.hex_6d.Thm_PositivityTheory_Xgn_QuotientUniformizationConjugate_sq_alg
-- name    : PositivityTheory.Xgn.QuotientUniformizationConjugate.sq_alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:57:53.769133+00:00
-- url     : https://prove2.me/theorems/dc6df68b-ada3-522b-a437-c622852ad25c
-- title:
--   Quotient Uniformization Conjugate: sq alg
-- statement:
--   The Quotient Uniformization Conjugate construction uses the sq alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/HeightBoundComplexConjugate.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/HeightBoundComplexConjugate.lean#L18-L25

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_6a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartBaseChangeStatement
import Definitions.hex_c8.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUniqueStatement
import Definitions.hex_17.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugateStatement
import Definitions.hex_f2.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IsPrincipalIffOfBaseChange
import Definitions.hex_59.hex_98.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HeightBoundComplexConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.QuotientUniformizationConjugate

theorem PositivityTheory.Xgn.QuotientUniformizationConjugate.sq_alg {R R' : Type} [CommRing R] [CommRing R'] (e : R →+* R') :
    spMap (dualMap e) ≫ spMap (algebraMap R (DualNumber R)) = spMap (algebraMap R' (DualNumber R')) ≫ spMap e := by sorry
