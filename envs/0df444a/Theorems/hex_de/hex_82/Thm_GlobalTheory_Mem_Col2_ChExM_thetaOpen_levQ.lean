-- Prove2me | Theorems.hex_de.hex_82.Thm_GlobalTheory_Mem_Col2_ChExM_thetaOpen_levQ
-- name    : GlobalTheory.Mem.Col2.ChExM.thetaOpen_levQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:52:17.544093+00:00
-- url     : https://prove2.me/theorems/de82b2dd-1ed5-57da-85d0-f773ab2addd2
-- title:
--   Ch Ex M: theta Open lev Q
-- statement:
--   The Ch Ex M construction uses the theta Open lev Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteOrderChartsMiddleSteps.lean#L217-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteOrderChartsMiddleSteps.lean#L217-L219

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_90.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepLevelConjBaseLatticeUnitaryStatement
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitLocalLevelFirstFactorReadsComponentStatement
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBasePointUnitaryNormalisesLevelStatement
import Definitions.hex_93.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalLevelCharacterFiniteOrderStatement
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenLevelCutByCosetStabiliserStatement
import Definitions.hex_ea.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugatedChartDataLocalLevelAtQStatement
import Definitions.hex_ef.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExactOfIsAdelicPointOfFramedLatticeStatement
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLevelIffFramesOnPointsStatement
import Definitions.hex_71.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartCharacterFramesOnPointsStatement
import Definitions.hex_77.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartClassesBijectiveOrbitsFramedLatticesStatement
import Definitions.hex_6a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartClassStabiliserRationalPartsStatement
import Definitions.hex_33.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetMovesWithFrameChangeStatement
import Definitions.hex_ad.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepPointDeterminedByLatticeInvariantsStatement
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetsInFramesEqIffReductionsStatement
import Definitions.hex_5a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepPointGivenReductionsCosetsStatement
import Definitions.hex_f3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetTwistPrimeEmptyOrCosetStatement
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelAtTwistPrimesIsOpenStatement
import Definitions.hex_81.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotUnderTwistPrimeStatement
import Definitions.hex_d5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteOrderChartsMiddleSteps
import Theorems.hex_f8.hex_cc.Thm_GlobalTheory_Mem_Col2_ChEx_thetaOpen_levQ
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChExM
open GlobalTheory.Mem.Col2.ChEx
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
    {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
    {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}

theorem GlobalTheory.Mem.Col2.ChExM.thetaOpen_levQ (hL : L.Ok Ch sel mu cst G m2) (hd : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K), P ∉ Pr.vGs) (j : ℕ) (b : L.β j) :
    ThetaOpen (L.levQ j b) := by sorry
