-- Prove2me | Theorems.hex_e6.hex_ce.Thm_GlobalTheory_ShFam_Imm_immersion
-- name    : GlobalTheory.ShFam.Imm.immersion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:37:16.324184+00:00
-- url     : https://prove2.me/theorems/e6ce3c03-6bf9-517f-be32-8cd17f341f1a
-- title:
--   Imm: immersion
-- statement:
--   The Imm construction uses the immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartDerivativeInjective.lean#L119-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartDerivativeInjective.lean#L119-L258

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_71.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvaluationHolomorphicOnFramesStatement
import Definitions.hex_43.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixFamilyCriticalRowsStatement
import Definitions.hex_4d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodTransformationUnitaryStatement
import Definitions.hex_9d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBasisDeterminantUnitStatement
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameMoebiusRowRelationStatement
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizedFamilyChartIndexStatement
import Definitions.hex_21.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDerivativeInjective
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat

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
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Imm
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp)

theorem GlobalTheory.ShFam.Imm.immersion : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp)
    (c : AlgChart (genStr s.T.Z) κ.σ₀ S.Dw.dim), ∀ z ∈ DomI D.what₂.Tau j (N - j), s.toCpt L k z ∈ c.e.source →
    Function.Injective (fderiv ℂ (fun v => c.e (s.toCpt L k (unflat v))) (flat z)) := by sorry
