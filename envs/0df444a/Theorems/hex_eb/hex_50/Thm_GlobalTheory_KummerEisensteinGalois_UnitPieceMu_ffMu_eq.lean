-- Prove2me | Theorems.hex_eb.hex_50.Thm_GlobalTheory_KummerEisensteinGalois_UnitPieceMu_ffMu_eq
-- name    : GlobalTheory.KummerEisensteinGalois.UnitPieceMu.ffMu_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:57:42.297833+00:00
-- url     : https://prove2.me/theorems/eb50cdf4-8543-5bb0-bb32-158d95b5b0f1
-- title:
--   Unit Piece Mu: ff Mu eq
-- statement:
--   The Unit Piece Mu construction uses the ff Mu eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DropConst.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DropConst.lean#L11-L24

import Mathlib
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_df.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefPosEqZero
import Definitions.hex_cf.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DropConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece Finset
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPieceMu
variable {K : Type} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.UnitPieceMu.ffMu_eq (N p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) (a₀ : ℤ) (s : ℕ) :
    ffMu N p m k ψ a₀ s = ∑ q ∈ (s : ℤ).divisorsAntidiag,
      if ¬ (p : ℤ) ∣ q.1 ∧ ¬ (p : ℤ) ∣ q.2 ∧ q.1 ≡ a₀ [ZMOD N] then
        (q.2.sign : K) * (ψ (q.1 : ZMod (p ^ m)) * (q.1 : K) ^ (k - 2)) else 0 := by sorry
