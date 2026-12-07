-- Prove2me | Theorems.hex_e6.hex_34.Thm_GlobalTheory_CompanionTheory_ProdAdm_isAdmissible_multiProd_smIrr
-- name    : GlobalTheory.CompanionTheory.ProdAdm.isAdmissible_multiProd_smIrr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:04:10.511186+00:00
-- url     : https://prove2.me/theorems/e63441ab-466c-5b60-a185-1861d752ea42
-- title:
--   Prod Adm: is Admissible multi Prod sm Irr
-- statement:
--   The Prod Adm construction uses the is Admissible multi Prod sm Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleParabolicInduction.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleParabolicInduction.lean#L8-L14

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
import Definitions.hex_87.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AdmProd
import Definitions.hex_2a.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleParabolicInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdAdm

theorem GlobalTheory.CompanionTheory.ProdAdm.isAdmissible_multiProd_smIrr (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {c n : ℕ} (N : Fin c → ℕ) (h : ∑ i, N i = n)
    (σ : ∀ i, GlobalTheory.CuspRep.SmIrr (GL (Fin (N i)) k)) :
    GlobalTheory.PRep.IsAdmissible (GlobalTheory.SmGL.multiProd (GlobalTheory.SmGL.stdBlocks N h) fun i => (σ i).ρ) := by sorry
