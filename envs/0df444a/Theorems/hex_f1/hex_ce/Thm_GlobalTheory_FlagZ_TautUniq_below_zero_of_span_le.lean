-- Prove2me | Theorems.hex_f1.hex_ce.Thm_GlobalTheory_FlagZ_TautUniq_below_zero_of_span_le
-- name    : GlobalTheory.FlagZ.TautUniq.below_zero_of_span_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:56:21.561866+00:00
-- url     : https://prove2.me/theorems/f1ce54ef-eaea-5c9b-aff7-40a83b5f0d21
-- title:
--   Taut Uniq: below zero of span le
-- statement:
--   The Taut Uniq construction uses the below zero of span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalFlagMapUnique.lean#L25-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalFlagMapUnique.lean#L25-L54

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecSecCol
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_2d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepMapSectionRangeStatement
import Definitions.hex_ae.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagMapUnique
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open scoped Classical
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.TautUniq
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB

theorem GlobalTheory.FlagZ.TautUniq.below_zero_of_span_le : ∀ (N : ℕ) (A : Type) [CommRing A] (g h : GL (Fin N) A) (l : Fin (N + 1)),
    Submodule.span A (Set.range fun j : Fin l => fun i => h.1 i (Fin.castLE l.is_le j)) ≤
      Submodule.span A (Set.range fun j : Fin l => fun i => g.1 i (Fin.castLE l.is_le j)) →
    ∀ i j : Fin N, (j : ℕ) < l → (l : ℕ) ≤ i → (g⁻¹ * h).1 i j = 0 := by sorry
