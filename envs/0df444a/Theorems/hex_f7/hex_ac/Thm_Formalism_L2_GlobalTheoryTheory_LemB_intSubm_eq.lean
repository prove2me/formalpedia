-- Prove2me | Theorems.hex_f7.hex_ac.Thm_Formalism_L2_GlobalTheoryTheory_LemB_intSubm_eq
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.intSubm_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:46:00.368286+00:00
-- url     : https://prove2.me/theorems/f7acd774-1812-5fdf-80e5-f559da79bc84
-- title:
--   Lem B: int Subm eq
-- statement:
--   The Lem B construction uses the int Subm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/PairingAdjointness.lean#L15-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/PairingAdjointness.lean#L15-L56

import Definitions.hex_c0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_PairingEqLimitPairing
import Definitions.hex_ea.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_PairingAdjointness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.LemB.intSubm_eq (w : D.what₂.places.Pl) {N : ℕ} (lam : D.what₂.Tau → DomWeight N) (κ : D.what₂.Tau → Type)
    [∀ τ, Fintype (κ τ)] (b : ∀ τ, Module.Basis (κ τ) ℤ (delSq ℤ N (lam τ))) :
    intSubm D w lam = tenSpan κ (fun τ k => MvPolynomial.map (Int.castRingHom ℂ)
      ((b τ k : delSq ℤ N (lam τ)) : MvPolynomial (Fin N × Fin N) ℤ)) (bwA_Ow D w) := by sorry
