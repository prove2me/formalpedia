-- Prove2me | Theorems.hex_ee.hex_68.Thm_P2M_GlobalTheory_ConstLat_EigenMinor_supN_zero__e0f2396f62b1
-- name    : P2M_GlobalTheory_ConstLat_EigenMinor_supN_zero__e0f2396f62b1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:13:38.36392+00:00
-- url     : https://prove2.me/theorems/ee68a969-3ac5-595a-a569-2319e16fd3d7
-- title:
--   P2 M Global Theory Const Lat Eigen Minor sup N zero  e0f2396f62b1: P2 M Global Theory Const Lat Eigen Minor sup N zero  e0f2396f62b1
-- statement:
--   The P2 M Global Theory Const Lat Eigen Minor sup N zero  e0f2396f62b1 construction uses the P2 M Global Theory Const Lat Eigen Minor sup N zero  e0f2396f62b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L14-L15

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequalityStatement
import Definitions.hex_00.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvalues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.EigenMinor
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)

theorem P2M_GlobalTheory_ConstLat_EigenMinor_supN_zero__e0f2396f62b1 {n : ℕ} : supN w (0 : Fin n → K) = 0 := by sorry

alias «GlobalTheory».«ConstLat».«EigenMinor».«supN_zero'» := P2M_GlobalTheory_ConstLat_EigenMinor_supN_zero__e0f2396f62b1
