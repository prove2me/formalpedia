-- Prove2me | Theorems.hex_ee.hex_ef.Thm_GlobalTheory_CompanionTheory_SplitInf_haar_split
-- name    : GlobalTheory.CompanionTheory.SplitInf.haar_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:24:49.662388+00:00
-- url     : https://prove2.me/theorems/eeeff973-13a0-57d4-944b-98a8ac600e1c
-- title:
--   Split Inf: haar split
-- statement:
--   The Split Inf construction uses the haar split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L80-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L80-L95

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitInf
variable {G H : Type} [Group G] [Group H]

theorem GlobalTheory.CompanionTheory.SplitInf.haar_split {A B : Type} [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] (e : G ≃ₜ* A × B) (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ (μ₁ : Measure A) (μ₂ : Measure B), μ₁.IsHaarMeasure ∧ μ₂.IsHaarMeasure ∧ μ.map e = μ₁.prod μ₂ := by sorry
