-- Prove2me | Theorems.hex_de.hex_2a.Thm_GlobalTheory_CompanionTheory_ActTr_hint_lin
-- name    : GlobalTheory.CompanionTheory.ActTr.hint_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:43:35.450363+00:00
-- url     : https://prove2.me/theorems/de2aa91a-6516-58d0-9a17-8e97e9521835
-- title:
--   Act Tr: hint lin
-- statement:
--   The Act Tr construction uses the hint lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintConstMul.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintConstMul.lean#L44-L55

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_9e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSat2InvTConj
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_c7.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ActTr
variable {Γ Γ' : Type} [Group Γ] [Group Γ']
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']

theorem GlobalTheory.CompanionTheory.ActTr.hint_lin {K L : Subgroup Γ} {C : Set Γ} (hK : IsCompact (K : Set Γ)) (hL : IsOpen (L : Set Γ)) (hLK : L ≤ K)
    (hC : IsCompact C) : ∃ (T : Finset (Γ ⧸ L)) (c : ℂ), ∀ u : Γ → ℂ, (∀ l ∈ L, ∀ x, u (x * l) = u x) →
      (∀ x, u x ≠ 0 → x ∈ C) → hint K u = c * ∑ q ∈ T, u q.out := by sorry
