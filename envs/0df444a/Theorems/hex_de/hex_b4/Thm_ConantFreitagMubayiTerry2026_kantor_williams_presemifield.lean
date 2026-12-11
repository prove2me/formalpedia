-- Prove2me | Theorems.hex_de.hex_b4.Thm_ConantFreitagMubayiTerry2026_kantor_williams_presemifield
-- name    : ConantFreitagMubayiTerry2026.kantor_williams_presemifield
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:31:31.719628+00:00
-- url     : https://prove2.me/theorems/deb46cbc-6f34-59bf-ba61-f44ff467ce0c
-- title:
--   Lemma 2.8 (Kantor-Williams): the Kantor-Williams multiplication is a presemifield
-- statement:
--   If F is a finite field of characteristic 2 with a strictly increasing chain of subfields K_1 < ... < K_t < F and [F : K_1] odd, then the Kantor-Williams multiplication for any parameters w_1, ..., w_t is biadditive and has no zero divisors.
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 2.4, Lemma lem:KW (Kantor and Williams, Proposition 2.19)

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem kantor_williams_presemifield {F : Type} [Field F] [Fintype F] [CharP F 2] {t : ℕ}
    (K : Fin t → Subfield F) (ω : Fin t → F) (hK : StrictMono K)
    (htop : ∀ h : 0 < t, K ⟨t - 1, by omega⟩ < ⊤)
    (hodd : ∀ h : 0 < t, Odd (Module.finrank (K ⟨0, h⟩) F)) :
    IsPresemifieldMul (kwMul K ω) := by sorry

end ConantFreitagMubayiTerry2026
