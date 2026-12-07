-- Prove2me | Theorems.hex_f3.hex_9c.Thm_GlobalTheory_CompanionTheory_GL2Factorization_ZU_SphericalWhittakerGL2_diag_uniformizer_eq_torus_mul_integral
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.ZU.SphericalWhittakerGL2.diag_uniformizer_eq_torus_mul_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:49:06.799734+00:00
-- url     : https://prove2.me/theorems/f39c591c-4840-5ff7-8040-9963f43ba2cc
-- title:
--   Spherical Whittaker GL2: diag uniformizer eq torus mul integral
-- statement:
--   The Spherical Whittaker GL2 construction uses the diag uniformizer eq torus mul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL2Diag.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL2Diag.lean#L14-L26

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_06.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedDiagonalAction
import Definitions.hex_04.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL2Diag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.ZU GlobalTheory.CompanionTheory.GL2Factorization.ZU.SphericalWhittakerGL2

theorem GlobalTheory.CompanionTheory.GL2Factorization.ZU.SphericalWhittakerGL2.diag_uniformizer_eq_torus_mul_integral {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a b : ℤ) :
    ∃ k ∈ GLnLocal.integralGL F 2, (d2 (unifUnit F ^ a) (unifUnit F ^ b) : GL (Fin 2) F) =
      Iwasawa.torusPow F 2 ![a, b] * k := by sorry
