-- Prove2me | Theorems.hex_fb.hex_96.Thm_GlobalTheory_SwapTrue_rootSym_support
-- name    : GlobalTheory.SwapTrue.rootSym_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T07:06:26.135511+00:00
-- url     : https://prove2.me/theorems/fb96673d-afb6-5a5d-a43d-1f578b54d3aa
-- title:
--   Swap True: root Sym support
-- statement:
--   The Swap True construction uses the root Sym support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapFlagArithDegreeChern.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapFlagArithDegreeChern.lean#L24-L32

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousLinPow
import Definitions.hex_9b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineBundleInducedArithStatement
import Definitions.hex_5a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFunctionFlagDegree
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_a6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportionalStatement
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapFlagArithDegreeChern
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_00.hex_dd.Thm_GlobalTheory_BcRead_rootSym_support
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
open scoped Classical
open GlobalTheory GlobalTheory.SwapTrue

theorem GlobalTheory.SwapTrue.rootSym_support {D : D7} (O : Setup D) (Pc : Finset ℕ) (R : ℝ) (x : DV.Rt D.what₂.Tau O.N) :
    ∀ a ∈ (rootSym O.S.Dw (ArIn.ind Pc) (some R) (DV.tauEmb D x.1) x.2).support, {q | a.1 q = true}.Finite ∧ a.2.1 = some R := by sorry
