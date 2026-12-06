-- Prove2me | Theorems.hex_f7.hex_cd.Thm_GlobalTheory_SmallerParahoric_exists_cut
-- name    : GlobalTheory.SmallerParahoric.exists_cut
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:58:34.873485+00:00
-- url     : https://prove2.me/theorems/f7cdae75-eb71-505e-b880-64d3e1ef10e8
-- title:
--   Smaller Parahoric: exists cut
-- statement:
--   The Smaller Parahoric construction uses the exists cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemSmallerParahoricLevelModFirstBlocks.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemSmallerParahoricLevelModFirstBlocks.lean#L17-L44

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_0a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSmallerParahoricLevelModFirstBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SmallerParahoric
open GlobalTheory.LevelProduct

theorem GlobalTheory.SmallerParahoric.exists_cut {D : D7} (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (h : GA D V) (hS : Lev.finE V h ∈ St β)
    (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) :
    ∃ k : GA D V, Lev.finE V k ∈ St β ∧ ∀ PP : Pl D.host.E,
      (PP.under (𝓞 D.host.F) ∈ S → redFn β PP (Lev.finE V k) = redFn β PP (Lev.finE V h)) ∧
      (PP.under (𝓞 D.host.F) ∉ S → redFn β PP (Lev.finE V k) = 1) := by sorry
