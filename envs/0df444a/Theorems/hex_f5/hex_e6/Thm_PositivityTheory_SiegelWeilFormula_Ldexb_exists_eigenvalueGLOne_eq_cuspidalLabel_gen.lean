-- Prove2me | Theorems.hex_f5.hex_e6.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_exists_eigenvalueGLOne_eq_cuspidalLabel_gen
-- name    : PositivityTheory.SiegelWeilFormula.Ldexb.exists_eigenvalueGLOne_eq_cuspidalLabel_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:17:27.862919+00:00
-- url     : https://prove2.me/theorems/f5e69e02-1cde-58c8-8ef8-e7310909104f
-- title:
--   Ldexb: exists eigenvalue GLOne eq cuspidal Label gen
-- statement:
--   The Ldexb construction uses the exists eigenvalue GLOne eq cuspidal Label gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/ExistsEigenvalueGLOneEqCuspidalLabelGen.lean#L44-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/ExistsEigenvalueGLOneEqCuspidalLabelGen.lean#L44-L58

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_11.hex_34.Def_Development_WeilBound_ThetaLifts_LatticeBasics_StdExOf
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_19.hex_68.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtInt
import Definitions.hex_98.hex_5c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_UnitHermitianSpace
import Definitions.hex_f0.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_ExistsEigenvalueGLOneEqCuspidalLabelGen
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.Ldexb.exists_eigenvalueGLOne_eq_cuspidalLabel_gen {B : Base F E} (hB : B.IsGood σ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Y₀ : Spc F E n) (b₀ : GL (Fin n ⊕ Fin n) E) (K₀ : Subgroup (G2 σ Y₀)) (a₀ : G2 σ Y₀ → ℝ),
      IsFrame2 σ Y₀ b₀ ∧ b₀.1ᵀ * dbl Y₀.J * b₀.1.map σ = Ald.jeps n 1 ∧
      IsStdK (σ := σ) (Y := Y₀) B b₀ K₀ ∧ IsHgt K₀ a₀ := by sorry
