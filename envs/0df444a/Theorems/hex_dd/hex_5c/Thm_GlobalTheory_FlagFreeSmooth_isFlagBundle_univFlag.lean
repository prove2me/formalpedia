-- Prove2me | Theorems.hex_dd.hex_5c.Thm_GlobalTheory_FlagFreeSmooth_isFlagBundle_univFlag
-- name    : GlobalTheory.FlagFreeSmooth.isFlagBundle_univFlag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:54:07.167749+00:00
-- url     : https://prove2.me/theorems/dd5c9c60-74ca-5058-8a60-3381878653ff
-- title:
--   Flag Free Smooth: is Flag Bundle univ Flag
-- statement:
--   The Flag Free Smooth construction uses the is Flag Bundle univ Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeFlagBundleSmoothRelativeDim.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeFlagBundleSmoothRelativeDim.lean#L112-L117

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProductOfEach
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleTransportAlongIso
import Definitions.hex_9b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleBaseChangeAltBis
import Definitions.hex_1e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackFreeModuleIsoStatement
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_1f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyLiftExistsStatement
import Definitions.hex_45.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyLiftUniqueStatement
import Definitions.hex_9c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalSubbundleRankStatement
import Definitions.hex_5e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoInclLast
import Definitions.hex_b0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeFlagBundleSmoothRelativeDim
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.FlagFreeSmooth
open GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ

theorem GlobalTheory.FlagFreeSmooth.isFlagBundle_univFlag (ι : Type) [Fintype ι] (N : ℕ) :
    IsFlagBundle (flStr ι N) (fun _ : ι => SheafOfModules.free (R := (Sp ℤ).ringCatSheaf) (Fin N)) (fun _ => N)
      (univFlag ι N) := by sorry
