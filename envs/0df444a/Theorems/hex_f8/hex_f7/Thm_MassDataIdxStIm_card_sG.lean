-- Prove2me | Theorems.hex_f8.hex_f7.Thm_MassDataIdxStIm_card_sG
-- name    : MassDataIdxStIm.card_sG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:55:07.18019+00:00
-- url     : https://prove2.me/theorems/f8f7063e-a3ae-593b-a84a-17af187f480d
-- title:
--   Mass Data Idx St Im: card s G
-- statement:
--   The Mass Data Idx St Im construction uses the card s G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/CardNuGZmod.lean#L55-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/CardNuGZmod.lean#L55-L80

import Definitions.hex_75.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_Block31OfBlocks
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix
open Formalism.DoubleCosetMeasures (IsUpUni upUniG)
open Formalism.FourierDecayAlt.S3 Formalism.L2.SG.TypedSets
variable {A : Type} [CommRing A] {r k : ℕ}

theorem MassDataIdxStIm.card_sG (K : Type) [Field K] [Fintype K] (r k : ℕ) :
    Nat.card (sG K r k) = Nat.card (GL (Fin k) K) * Nat.card {x : Matrix (Idx r k) (Idx r k) K // IsN x} := by sorry
