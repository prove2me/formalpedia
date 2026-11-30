-- Prove2me | Theorems.hex_eb.hex_4e.Thm_GlobalTheory_KummerEisensteinGalois_UnitPiece_eePos_eq
-- name    : GlobalTheory.KummerEisensteinGalois.UnitPiece.eePos_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:24:41.052013+00:00
-- url     : https://prove2.me/theorems/eb4e19d9-4da6-4d09-96a3-4e9b70c62ffa
-- title:
--   Unit Piece: ee Pos eq
-- statement:
--   The Unit Piece construction uses the ee Pos eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefPosEqZero.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefPosEqZero.lean#L44-L55

import Mathlib
import Definitions.hex_f5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharDoubleSumPrimePowEvalStatement
import Definitions.hex_df.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefPosEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece
variable {K : Type} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.UnitPiece.eePos_eq (N p m : ℕ) (ψ : DirichletCharacter K (p ^ m)) (t : ℤ) (ζ : K) (n : ℕ) :
    eePos N p m ψ t ζ false n = ∑ q ∈ (n : ℤ).divisorsAntidiag,
      if ¬ (p : ℤ) ∣ q.1 ∧ ¬ (p : ℤ) ∣ q.2 then
        (q.2.sign : K) * (ψ⁻¹ (q.2 : ZMod (p ^ m)) * (ζ ^ (p ^ m)) ^ (t * q.2)) else 0 := by sorry
