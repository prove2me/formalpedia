-- Prove2me | Theorems.hex_e8.hex_4d.Thm_GlobalTheory_FamTrace_PairsFwd_col_mem
-- name    : GlobalTheory.FamTrace.PairsFwd.col_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:28:19.948051+00:00
-- url     : https://prove2.me/theorems/e84d9e5b-270a-5479-82c5-16c7799d3209
-- title:
--   Pairs Fwd: col mem
-- statement:
--   The Pairs Fwd construction uses the col mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryLatticeImage.lean#L96-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryLatticeImage.lean#L96-L123

import Mathlib
import Definitions.hex_c9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsMatrixInFrameOfXZero
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianStepLevelOfChartFormsLevel
import Definitions.hex_3d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardDatumSplitPlacesOverLevelPrime
import Definitions.hex_f9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointBaseLatticeCoordsIntegralLastInPrimeStatement
import Definitions.hex_00.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairFrameCoordinatesIntegralAndFunctionaStatement
import Definitions.hex_72.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryLatticeImage
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Mem.Col2 ValuativeRel IsLocalRing
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FamTrace GlobalTheory.FamTrace.PairsFwd

theorem GlobalTheory.FamTrace.PairsFwd.col_mem {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJ : J = 1) (Lb : Submodule (𝓞 E) (Fin n → E))
    (hL : ∀ x ∈ Lb, ∀ j, ∃ r : 𝓞 E, x j = (r : E)) (v : HeightOneSpectrum (𝓞 F))
    (x : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F))
    (hx : ∀ y ∈ Formalism.UG.latS (F := F) (v.adicCompletion F) (intV E v) (Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet (σ : E →+* E) J Lb)),
      x *ᵥ y - y ∈ Formalism.UG.latS (F := F) (v.adicCompletion F) (intV E v) Lb) (s : Fin n) :
    (fun r => x r s - (1 : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) r s) ∈
      Formalism.UG.latS (F := F) (v.adicCompletion F) (intV E v) Lb := by sorry
