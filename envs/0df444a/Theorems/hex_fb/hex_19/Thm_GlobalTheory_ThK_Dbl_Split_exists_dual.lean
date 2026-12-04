-- Prove2me | Theorems.hex_fb.hex_19.Thm_GlobalTheory_ThK_Dbl_Split_exists_dual
-- name    : GlobalTheory.ThK.Dbl.Split.exists_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:55.583482+00:00
-- url     : https://prove2.me/theorems/fb1947f9-9b3b-5704-b2a5-c88924298210
-- title:
--   Split: exists dual
-- statement:
--   The Split construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnrSplitL.lean#L160-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnrSplitL.lean#L160-L197

import Mathlib
import Definitions.hex_47.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegrandEqOnPiece
import Definitions.hex_ce.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldUniformizerNormProperties
import Definitions.hex_8e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeneralLinearIntegralCompactOpen
import Definitions.hex_13.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemIntegralGLIffIntegralUnitDet
import Definitions.hex_ec.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeneralLinearUnimodularHaar
import Definitions.hex_9f.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IwasawaDecompositionUpperTriangular
import Definitions.hex_d7.hex_bb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplitL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Split
set_option hygiene false in
local notation "𝟙" => (1 : Matrix (Fin n) (Fin n) k)
set_option hygiene false in
local notation "𝟘" => (0 : Matrix (Fin n) (Fin n) k)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {O : Subring k} {ϖ : kˣ}
  {nrm : AbsoluteValue k ℝ} {q n : ℕ}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ThK.Dbl.Split.exists_dual (J : GL (Fin n) k) {p J₂ : GL (Fin n ⊕ Fin n) k} (hJ : J₂.1 = fromBlocks J.1 0 0 (-J.1)) {t : GL (Fin n) k}
    (h : p.1 * fromRows 𝟙 𝟙 = fromRows 𝟙 𝟙 * t.1) : ∃ t' : GL (Fin n) k,
      (J₂⁻¹).1 * (p⁻¹).1ᵀ * J₂.1 * fromRows 𝟙 𝟙 = fromRows 𝟙 𝟙 * t'.1 ∧
        GeneralLinearGroup.det t' = GeneralLinearGroup.det t * (GeneralLinearGroup.det p)⁻¹ := by sorry
