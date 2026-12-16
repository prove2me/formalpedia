-- Prove2me | Theorems.hex_f4.hex_b4.Thm_GlobalTheory_LieRead_CovolBasis_norm_natCast_of_not_dvd
-- name    : GlobalTheory.LieRead.CovolBasis.norm_natCast_of_not_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:27:28.173651+00:00
-- url     : https://prove2.me/theorems/f4b49b4f-b73e-5adb-92d4-e0a7e490cbd3
-- title:
--   Covol Basis: norm nat Cast of not dvd
-- statement:
--   The Covol Basis construction uses the norm nat Cast of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePadicGradingDet.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePadicGradingDet.lean#L20-L23

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_5b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDet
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
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead Matrix
open GlobalTheory GlobalTheory.LieRead GlobalTheory.LieRead.CovolBasis

theorem GlobalTheory.LieRead.CovolBasis.norm_natCast_of_not_dvd (p : ℕ) [Fact p.Prime] {s : ℕ} (h : ¬ p ∣ s) : ‖(s : ℂ_[p])‖ = 1 := by sorry
