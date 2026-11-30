-- Prove2me | Theorems.hex_ed.hex_06.Thm_GlobalTheory_SumDatum_bQuot_symm
-- name    : GlobalTheory.SumDatum.bQuot_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:17:51.757185+00:00
-- url     : https://prove2.me/theorems/ed06a88c-59a4-4d31-b1d4-2e3b1a99da81
-- title:
--   Sum Datum: b Quot symm
-- statement:
--   The Sum Datum construction uses the b Quot symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedOfIntegers.lean#L208-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedOfIntegers.lean#L208-L218

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSandwichDatumBlockSumStatement
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedOfIntegers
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
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.SumDatum
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p} {h₁ h₂ : ℕ}
  {D : Datum ε (h₁ + h₂) ℤ_[p]} {D₁ : Datum ε h₁ ℤ_[p]} {D₂ : Datum ε h₂ ℤ_[p]}

theorem GlobalTheory.SumDatum.bQuot_symm (hb : ∀ x y, D.bb (Fin.append x y) = Fin.append (D₁.bb x) (D₂.bb y))
    (Q : ((Fin (h₁ + h₂) → O) ⧸ D.Fil) ≃ₗ[O] ((Fin h₁ → O) ⧸ D₁.Fil) × ((Fin h₂ → O) ⧸ D₂.Fil))
    (hQ : ∀ z, Q (D.Fil.mkQ z) = (D₁.Fil.mkQ (fun i => z (Fin.castAdd h₂ i)),
        D₂.Fil.mkQ (fun j => z (Fin.natAdd h₁ j)))) (u) :
    bQuot D (Q.symm u) = Fin.append (bQuot D₁ u.1) (bQuot D₂ u.2) := by sorry
