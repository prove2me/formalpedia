-- Prove2me | Theorems.hex_f7.hex_eb.Thm_GlobalTheory_VertMix_expand
-- name    : GlobalTheory.VertMix.expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:05:06.564883+00:00
-- url     : https://prove2.me/theorems/f7ebab04-b9db-5ddc-9da9-26bb1b3d55af
-- title:
--   Vert Mix: expand
-- statement:
--   The Vert Mix construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightOfRationalSectionViaDivisor.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightOfRationalSectionViaDivisor.lean#L84-L95

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleSectionsAvoidClosedPoints
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverBaseChangeOfProperQuasiProjective
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverBaseChangeAndFiniteRestrict
import Definitions.hex_0b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermSumZeroOfPolynomialIdentityStatement
import Definitions.hex_cd.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeModLProjectiveStatement
import Definitions.hex_57.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOfRationalSectionViaDivisor
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_ee.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_FD_EigenframeMatrices_expand
import Theorems.hex_16.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalPerpBasis_expand
import Theorems.hex_e9.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
open GlobalTheory.Cartier
open GlobalTheory GlobalTheory.VertMix

theorem GlobalTheory.VertMix.expand {D : ℕ} (Φ : MvPolynomial (Option (Fin D)) ℝ →ₗ[ℝ] ℝ) (n : Fin D → ℤ) :
    Φ (MvPolynomial.X none * MvPolynomial.rename some (lin fun i => (n i : ℝ)) ^ D) =
      ∑ a : Fin D → Fin D, (∏ j, (n (a j) : ℝ)) *
        Φ (MvPolynomial.X none * ∏ j, MvPolynomial.X (some (a j))) := by sorry
