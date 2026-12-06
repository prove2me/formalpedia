-- Prove2me | Theorems.hex_ec.hex_b9.Thm_PositivityTheory_SiegelWeilFormula_KFP_OswGen_indicator_mem_SB
-- name    : PositivityTheory.SiegelWeilFormula.KFP.OswGen.indicator_mem_SB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:18:04.1358+00:00
-- url     : https://prove2.me/theorems/ecb97db2-89db-595b-a858-ef67a2f4503c
-- title:
--   Osw Gen: indicator mem SB
-- statement:
--   The Osw Gen construction uses the indicator mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WeilRepresentationGenerators/FockOf.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WeilRepresentationGenerators/FockOf.lean#L28-L36

import Definitions.hex_e8.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeilRepresentationGenerators_MulCoordMem
import Definitions.hex_af.hex_4c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeilRepresentationGenerators_HgSch
import Definitions.hex_17.hex_08.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeilRepresentationGenerators_FockOf
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_SplitWeil_Model_indicator_mem_SB
import Theorems.hex_06.hex_ac.Thm_GlobalTheory_StdVacuum_indicator_mem_SB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP PositivityTheory.SiegelWeilFormula.KFP.OswGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}

theorem PositivityTheory.SiegelWeilFormula.KFP.OswGen.indicator_mem_SB {X : Type} [TopologicalSpace X] {N : Set X} (ho : IsOpen N) (hc : IsClosed N)
    (hk : IsCompact N) : N.indicator (fun _ => (1 : ℂ)) ∈ SB X := by sorry
