-- Prove2me | Theorems.hex_e0.hex_d9.Thm_GlobalTheory_SplitResidue_card_eq_ncard_primesOver
-- name    : GlobalTheory.SplitResidue.card_eq_ncard_primesOver
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T19:43:17.977995+00:00
-- url     : https://prove2.me/theorems/e0d9b79f-6b5d-421f-8343-24c7ba096f7c
-- title:
--   Split Residue: card eq ncard primes Over
-- statement:
--   The Split Residue construction uses the card eq ncard primes Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardEqNcardPrimesOver.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardEqNcardPrimesOver.lean#L13-L31

import Mathlib
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_HermitianPerpSubgroup
import Definitions.hex_d5.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_ColumnDimensionRational
import Definitions.hex_cc.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemHatSmul
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_bc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardEqNcardPrimesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal Pointwise
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColCmp
open GlobalTheory GlobalTheory.SplitResidue

theorem GlobalTheory.SplitResidue.card_eq_ncard_primesOver (E : Type) [Field E] [NumberField E] {g : ℕ} (hg : g.Prime) :
    Nat.card {w : HeightOneSpectrum (𝓞 E) // (g : 𝓞 E) ∈ w.asIdeal} =
      (Ideal.primesOver (Ideal.span {(g : ℤ)}) (𝓞 E)).ncard := by sorry
