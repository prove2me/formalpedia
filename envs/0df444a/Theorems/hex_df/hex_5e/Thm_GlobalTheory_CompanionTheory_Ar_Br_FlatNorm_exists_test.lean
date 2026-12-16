-- Prove2me | Theorems.hex_df.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Br_FlatNorm_exists_test
-- name    : GlobalTheory.CompanionTheory.Ar.Br.FlatNorm.exists_test
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:46:17.939022+00:00
-- url     : https://prove2.me/theorems/df5e7b22-4c89-58ce-9906-e64434610d26
-- title:
--   Flat Norm: exists test
-- statement:
--   The Flat Norm construction uses the exists test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/UnfSectionNormBoundAtHeight.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/UnfSectionNormBoundAtHeight.lean#L26-L31

import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_f4.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotFlatExistsOfIsEmpty
import Definitions.hex_d4.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectors
import Definitions.hex_bf.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerivAt0CompLinMap
import Definitions.hex_be.hex_a2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LeadMinorSmulOne
import Definitions.hex_1e.hex_10.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_UnfSectionNormBoundAtHeight
import Theorems.hex_0b.hex_32.Thm_GlobalTheory_BoxIndep_exists_test
import Theorems.hex_56.hex_03.Thm_GlobalTheory_ChartBaseChange_exists_test
import Theorems.hex_9b.hex_69.Thm_GlobalTheory_InvExt_exists_test
import Theorems.hex_7e.hex_86.Thm_GlobalTheory_ZH_CoreTests_exists_test
import Theorems.hex_2a.hex_a3.Thm_GlobalTheory_ZJ_AddExt_exists_test

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.FlatNorm
open ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT Formalism.L2.LamCM
open scoped Matrix ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r}

theorem GlobalTheory.CompanionTheory.Ar.Br.FlatNorm.exists_test (f : Rul Xo c) {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S)
    (h : FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) y) :
    ∃ (p : TRing c.F) (ψ : p.R →ₐ[c.F] S) (y₀ : FrPt Xo c p.R), FrMap ψ y₀ y ∧ evR Xo c f y = ψ (f p y₀) := by sorry
